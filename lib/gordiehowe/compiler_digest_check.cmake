# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# Checks that the compiler digest (compiler_digest.cmake) covers the code
# the GordieHowe sources reach: walks the quoted #include graph from the
# seed sources and fails when it reaches a file of the source tree that is
# not among the digest's sources, naming each missing file's directory. Run
# as a test (the gordiehowe_compiler_digest_covers_includes test of
# CMakeLists.txt) with
#   SOURCES_FILE   a file of the digest's sources, one path per line
#   SEEDS_FILE     a file of the seed sources, one path per line
#   INCLUDE_ROOTS  the include roots, a ';'-separated list, in the
#                  compiler's order
#   DROP           optional: a regular expression; the digest's sources that
#                  match it are left out first (the test of the check
#                  itself, which must then fail)
# An include resolves as the compiler resolves it: against the including
# file's directory, then against each include root. One that resolves to no
# file of the tree (a system or external header) is outside the digest.
file(STRINGS ${SOURCES_FILE} SOURCES)
file(STRINGS ${SEEDS_FILE} TODO)
if(DEFINED DROP)
  list(FILTER SOURCES EXCLUDE REGEX "${DROP}")
endif()
# Sets of paths as variables: COVERED_<path> and SEEN_<path>.
foreach(F ${SOURCES})
  set("COVERED_${F}" 1)
endforeach()
set(MISSING "")
set(REACHED 0)
while(TODO)
  list(POP_FRONT TODO F)
  if(DEFINED "SEEN_${F}")
    continue()
  endif()
  set("SEEN_${F}" 1)
  math(EXPR REACHED "${REACHED} + 1")
  if(NOT DEFINED "COVERED_${F}")
    list(APPEND MISSING ${F})
  endif()
  get_filename_component(DIR ${F} DIRECTORY)
  file(STRINGS ${F} LINES REGEX "^[ \t]*#[ \t]*include[ \t]*\"[^\"]+\"")
  foreach(L ${LINES})
    string(REGEX REPLACE "^[ \t]*#[ \t]*include[ \t]*\"([^\"]+)\".*" "\\1" H
           "${L}")
    foreach(R ${DIR} ${INCLUDE_ROOTS})
      if(EXISTS ${R}/${H} AND NOT IS_DIRECTORY ${R}/${H})
        get_filename_component(P ${R}/${H} ABSOLUTE)
        list(APPEND TODO ${P})
        break()
      endif()
    endforeach()
  endforeach()
endwhile()
if(MISSING)
  set(DIRS "")
  foreach(F ${MISSING})
    get_filename_component(DIR ${F} DIRECTORY)
    list(APPEND DIRS ${DIR})
  endforeach()
  list(REMOVE_DUPLICATES DIRS)
  list(SORT DIRS)
  list(SORT MISSING)
  string(REPLACE ";" "\n  " DIRS "${DIRS}")
  string(REPLACE ";" "\n  " MISSING "${MISSING}")
  message(FATAL_ERROR
          "The compiler digest does not cover sources the GordieHowe "
          "sources include. Add their directories to "
          "GORDIEHOWE_DIGEST_DIRS (gordiehowe/CMakeLists.txt):\n  ${DIRS}\n"
          "The files:\n  ${MISSING}")
endif()
message(STATUS "The compiler digest covers the ${REACHED} sources reached.")
