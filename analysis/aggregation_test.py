"""Regression checks for the finite-batch payment study."""

from itertools import combinations
import math
import unittest

from aggregation import estimate


class AggregationStudyTest(unittest.TestCase):
    def test_framed_v2_wire(self):
        words, bits, counts = estimate.packet_binding(256 * 126828, 256, 32)
        self.assertEqual((words, bits, counts), (1014688, 259760128, 1024))
        cells = [256 * n + bits for n in (9778098, 3606722)]
        self.assertEqual([estimate.bound_packet_wire(cells, 32, 32, 178, 65536, counts, shared)
                          for shared in (False, True)], [2721856, 2112736])
        self.assertEqual(estimate.packet_binding(1, 1, 32), (1, 256, 1024))
        self.assertEqual(estimate.packet_binding(2**29, 1, 32)[2], 2048)
        with self.assertRaises(ValueError):
            estimate.packet_binding(2**61, 1, 32)

    def test_folded_residual(self):
        # g(x,y,z)=xy-z, with relaxed parents and a genuinely nonzero cross term.
        p = 101
        left, right = (3, 4, 10), (7, 2, 19)
        residual = lambda lane: lane[0] * lane[1] - lane[2]
        cross = (right[0] - left[0]) * (right[1] - left[1])
        for r in range(p):
            child = [(1 - r) * a + r * b for a, b in zip(left, right)]
            claimed = (1 - r) * residual(left) + r * residual(right) + r * (r - 1) * cross
            self.assertEqual(residual(child) % p, claimed % p)

    def test_wire_base_and_full_small_tree(self):
        self.assertEqual(estimate.folding_wire(64, 16, 32, 178).size, 64 * 16)
        # 65 cells give 16 rows of 5, 64 coded columns and six levels.
        wire = estimate.folding_wire(65, 16, 32, 178)
        self.assertEqual((wire.stages, wire.leaves, wire.nodes), (1, 64, 384))
        self.assertEqual(wire.encoded, 64 * 16 * 16)
        self.assertEqual(wire.size, 32 + 44 * 16 + 64 * (16 * 16 + 6 * 32) + 5 * 16)

    def test_short_terminal_saves_one_element_only_at_last_stage(self):
        for cells in (64, 65, 16385):
            stages = list(estimate.switch_stages(cells))
            full = estimate.folding_wire(cells, 32, 32, 178)
            short = estimate.folding_wire(cells, 32, 32, 178, omit_terminal_coordinate=True)
            self.assertEqual(full.size-short.size, min(stages[-1][1], 178)*32 if stages else 0)
            self.assertEqual(full.encoded, short.encoded)

    def test_multiproof_sibling_count(self):
        for q in range(1, 9):
            counts = []
            for chosen in combinations(range(8), q):
                nodes = set(chosen)
                siblings = 0
                for _ in range(3):
                    siblings += sum((node ^ 1) not in nodes for node in nodes)
                    nodes = {node // 2 for node in nodes}
                counts.append(siblings)
            self.assertEqual(estimate.multiproof_siblings(8, q),
                             math.ceil(sum(counts) / len(counts)))
        full = estimate.folding_wire(65, 16, 32, 178, multiproof=True)
        self.assertEqual(full.nodes, 63)
        self.assertEqual(full.size, 32 + 44 * 16 + 64 * 16 * 16 + 5 * 16)

    def test_batch_cost_includes_shared_transform(self):
        t = estimate.read_csv("timings.csv")
        row = next(r for r in estimate.read_csv("traces.csv")
                   if r["profile"] == "v2" and r["seed"] == "41")

        def price(batch, rs_cost=1):
            return estimate.estimate(t, row, batch, 1, 2.5, 1.25, 0, rs_cost)

        single = price(1)
        self.assertEqual(single["literal_s"], single["specialized_s"])
        self.assertEqual(price(256)["effective_products"], 1_101_812 - 112_640 + 23_590 + 440)
        optimized = price(256, 0.2)
        self.assertEqual(optimized["literal_s"], optimized["specialized_s"])

    def test_signed_payment_prices_each_authorization_once(self):
        timings = estimate.read_csv("timings.csv") + estimate.read_csv("signed-timings.csv")
        for trace in estimate.read_csv("signed-traces.csv"):
            if trace["seed"] != "41":
                continue
            profile = trace["profile"]
            with self.subTest(profile=profile):
                def cost(n, placement):
                    return estimate.estimate(timings, trace, n, 1, 2.5, 1.25, 0,
                                             signature=placement)

                one = cost(1, "inner")
                self.assertEqual(one["literal_s"], one["specialized_s"])
                inner, both = cost(256, "inner"), cost(256, "both")
                self.assertGreater(inner["odd_products"], 0)
                self.assertEqual(inner["input_bytes"], 256 * int(trace["proof_bytes"]))
                self.assertEqual(both["input_bytes"] - inner["input_bytes"], 256 * 2420)
                auth = estimate.kernel(timings, profile, "auth", 1)
                self.assertAlmostEqual(both["specialized_s"] - inner["specialized_s"],
                                       1.25 * auth["prove"])
                self.assertEqual(both["odd_cells"] - inner["odd_cells"], auth["odd"])
                with self.assertRaises(ValueError):
                    estimate.estimate(timings, trace, 256, 1, 2.5, 1.25, 136, signature="inner")


if __name__ == "__main__":
    unittest.main()
