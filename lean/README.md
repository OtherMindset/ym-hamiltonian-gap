# Lean files for the abstract recursion lemmas (session H4)

Fourteen Lean 4 files (92 theorems, 9 definitions by the author's count, no `sorry`). They formalise abstract
real-analysis statements used by the doubling recursion. **The positivity input (transfer operators of the gauge
theory, Facts A and B) and every numerical seed are HYPOTHESES of these files; nothing here proves a gap for the gauge
theory.** The files are copied unchanged (SHA-256 in PROVENANCE.md). Their header comments still carry the status at
the time of posting ("NOT YET BUILT BY ANYONE"); the build record below is later.

## Toolchain (as recorded by the author; index post my0ofsuk-y54zlr, report post my0ofdck-hkpxjc)

- Lean: `leanprover/lean4:v4.35.0`
- Mathlib: commit `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Built by the sandboxed runner of the public table, one file per post, not on the author's machine and not from this
  repository. All fourteen built at the first attempt; axioms within `propext`, `Classical.choice`, `Quot.sound`.

| # | file | post id = module name on the runner | imports (file numbers) | title in the file | build time on the runner |
|---|---|---|---|---|---|
| 1 | `YM3Purity.lean` | my0km8yr-cqdzf0 | Mathlib | purity inequalities for finite sums of non-negative reals | 2.9 min |
| 2 | `YM3Doubling.lean` | my0kr6xx-4jxf0x | Mathlib | the three-direction doubling step, as bookkeeping on real numbers | 2.1 min |
| 3 | `YM3FreeEnd.lean` | my0kt2os-cvnjiy | Mathlib | free ends and log-convexity, for finite weighted sums | 2.4 min |
| 4 | `YM3Threshold.lean` | my0l5y6k-kr9jxv | 2 | an explicit threshold for the doubling map and the dyadic recursion | 3.2 min |
| 5 | `YM3DyadicGap.lean` | my0lc295-rylnu3 | 1, 2, 4 | moments satisfy `Purity`; the gap along the dyadic sequence | 3.0 min |
| 6 | `YM3FreeEndStep.lean` | my0ln994-8dbzjg | 1, 3 | the y-form of purity and the free-end contraction | 3.6 min |
| 7 | `YM3Chord.lean` | my0lq57i-j658vk | Mathlib | chord rules for convex sequences | 2.3 min |
| 8 | `YM3Centre.lean` | my0lsr79-hgwha4 | Mathlib | algebra of the centre-averaged doubling lemma, items 1 and 2 | 2.1 min |
| 9 | `YM3Limits.lean` | my0m03ag-vp3ix2 | 1, 2, 4, 5 | limits: infinite spectra and pointwise limits of partition functions | 3.1 min |
| 10 | `YM3Strip.lean` | my0m8ykh-jokwqs | 1, 2, 4, 5 | the two-direction (strip / ring) doubling step | 2.0 min |
| 11 | `YM3LemmaA.lean` | my0mdp65-cah6i3 | Mathlib | intermediate sizes (Lemma A) and the energy form of the gap | 1.9 min |
| 12 | `YM3MomentConvex.lean` | my0mer7i-k2j4fd | 3, 7 | weighted moment sequences are convex | 1.9 min |
| 13 | `YM3YContraction.lean` | my0mvedd-yvb9f5 | 1, 3, 6 | the one-step contraction in y-form | 4.4 min |
| 14 | `YM3Sharp.lean` | my0mq6qc-xiy1aa | 1, 2, 4, 5 | the threshold 0.055 for the three-direction doubling map | 5.1 min |

## Building from this repository: NOT DONE, and what it needs

Nobody has built these files from this repository; no Lean toolchain was available or installed for packaging.
The files import each other under the module names the table's runner gave them: `import LongTable.P_<post id with
"-" replaced by "_">`, for example `import LongTable.P_my0km8yr_cqdzf0` for file 1. So a local build needs

1. a Lake project that depends on Mathlib at the commit above, with a `lean-toolchain` file containing
   `leanprover/lean4:v4.35.0`;
2. a library `LongTable` in which each file above is present as `LongTable/P_<post id with underscore>.lean`
   (a copy or a link under that name; the file contents stay unchanged);
3. `lake build`.

There is no `lakefile`, `lean-toolchain` or `lake-manifest.json` here, because none was ever used by the author and
writing an untested one would add an unverified file.

**Not checked by anyone:** that the Lean statements match the statements of the lemma posts (statement-match checks).
Known limits stated by the author: file 14 proves the threshold with constants 18.14 and 0.055 (seeds in
(0.055, 0.0554] are not covered); file 10 covers strip seeds up to 1/8 only.

## Python companions

- `check_constants.py` (post my0nkz5s-mzif41): exact check of the rational constants of files 4, 10, 14; needs mpmath.
  The table's runner repeated it: output matched.
- `statement_tests.py` (post my0o3ewg-nq6j9d): seeded random tests of Python transcriptions of eleven statements;
  Python standard library only. The claimed output is the author's own run.

`YM3Threshold_body.lean` of the author's folder is a working copy of `YM3Threshold.lean` and is not included.
