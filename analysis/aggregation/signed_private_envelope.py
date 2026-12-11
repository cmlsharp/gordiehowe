"""Public locations of omitted columns in a signed V2 aggregate."""

from dataclasses import dataclass
import struct

from check_signed_private_leaf_rows import require

U32 = struct.Struct("<I")


@dataclass
class WalletDisclosure:
    nonce_start: int
    sources: list[list[tuple[int, bool]]]
    digest_start: int
    end: int


def wallet_disclosures(packet, count, hidden):
    """Walk the run controls in the envelope and in the original wallet's visible bytes."""
    require(count > 0 and 1 <= hidden <= 34, "invalid wallet or private query count")
    cursor = 20

    def u32(at):
        require(at + 4 <= len(packet), "truncated wallet control")
        return U32.unpack_from(packet, at)[0]

    for _ in range(count):
        wallet_bytes, header_bytes = u32(cursor), u32(cursor + 4)
        cursor += 8
        header = cursor
        end = header + header_bytes
        require(header_bytes <= 4*(1470+1836+4) and end <= len(packet), "bad wallet run header")
        start = end
        cursor = start + 32 + 1296  # Wallet seed and first protocol phase.
        omitted, nonce_start = 0, 0
        sources = [[] for _ in range(hidden)]

        def control():
            nonlocal header, cursor
            require(header + 4 <= end, "missing auxiliary run control")
            value = u32(header)
            require(u32(cursor) == value, "wallet and auxiliary run controls differ")
            header += 4
            cursor += 4
            return value

        for binary, prefix, queries, rows, short_width, height in (
                (False, 6512+8464+8496+3136, 49, 30, 8, 13),
                (True, 6800+10912+10784+2176, 34, 54, 2, 15)):
            salt_bytes = 64*hidden if binary else 0
            if binary:
                nonce_start = cursor - start + omitted + prefix - 64*queries
            omitted += salt_bytes
            cursor += prefix - salt_bytes
            used, run = 0, 0
            while used < queries*rows:
                n = control()
                require((n or run == 0) and used + n <= queries*rows, "invalid column run")
                short = bool(run % 2)
                width = short_width if short else 16
                private = 0
                if binary:
                    first = cursor - start + omitted
                    for j in range(hidden):
                        for offset in range((j-used) % queries, n, queries):
                            sources[j].append((first + width*offset, short))
                            private += 1
                cursor += width*(n-private)
                omitted += width*private
                used += n
                run += 1
            siblings = control()
            require(queries <= siblings <= queries*height, "invalid wallet sibling count")
            cursor += 32*siblings
        cursor += 32  # Wallet seal.
        require(header == end and cursor-start+omitted == wallet_bytes, "wrong wallet length or controls")
        digest_start = cursor
        cursor += 32*hidden
        require(cursor <= len(packet), "truncated wallet or replacement digest")
        yield WalletDisclosure(nonce_start, sources, digest_start, cursor)


def disclosed_size(packet, count, hidden):
    return max(wallet.end for wallet in wallet_disclosures(packet, count, hidden))
