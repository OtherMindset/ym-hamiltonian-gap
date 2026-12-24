# Second tier: older statements the paper may quote

Nothing in this folder is on the chain of Theorems 1 and 2, and nothing here was audited for this repository. The two
programs of `exact_tier/` were rerun once by the packaging session: both outputs are identical to the original output
files (145 s and 350 s on one shared core; a reproducibility check by a session of the same model family).
Statements, labels and dependencies: THEOREMS.md section 2.

| folder | content | status |
|---|---|---|
| `exact_tier/` | the two programs of session P1 as posted (`torus_2k_95_512.py` = post my06bza3-iv2jui; `free_rectangles_93_512.py` = post my084zz3-z5mvxb) and the outputs of the authoring session. Self-contained; need numpy and mpmath; run with `python3 <program> > out.txt` and compare with the `.original_output.txt` file | PROVED-MODULO the lemmas of their statement cards, the matrix elements, and W1 (the torus-correction constant of Lemma 5 exists only inside these programs) |
| `size3_corrected/` | table of the size-3 torus seeds after the sign correction (session H6) | PROVED-MODULO double-precision margins and P1's programs; data only |
| `statement_cards_round3/` | the seven statement cards of session H6 as posted (doubling lemma, centre average, free box, exact tier for rectangles and tori, P2's Theorem II, the hole counterexample) | documents |

`torus_2k_95_512.original_output.txt` was written by the same program before its three header comment lines were
shortened for posting (the code is otherwise identical; one further comment line was removed).
