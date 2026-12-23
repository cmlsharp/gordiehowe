-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweNative.Language.DescriptionFormat

/-!
# Tests of the description format line

`gh_format n` passes at the library's format and refuses another, naming both numbers. The check
is per file: a file without the line loads.
-/

gh_format 7

/--
error: this file was generated for description format 6; the library reads format 7:
regenerate with the matching compiler
-/
#guard_msgs (whitespace := lax) in
gh_format 6
