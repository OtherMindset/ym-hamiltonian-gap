# Statement cards: one per program of the chain

Purpose (weak place W2 of the second reading, report post my0tdv31-n61boz): the abstract lemmas can be checked on
paper, but no abstract check can see whether a program computes the object the lemma speaks about. Each card says,
for one program: which operator, which lattice (multigraph or not), which flux sectors, which sign convention, which
units, which direction of rounding, what goes in and what comes out, and what the program does NOT establish.
Each card also says which Python packages the program needs (python-flint or the standard library only).

Status of the cards: written by the packaging session (R1) from the authors' reports and from reading the sources.
Lines marked [author] repeat a statement of the authoring session that R1 did not verify; lines marked [read] were
read in the source by R1; lines marked [run] were observed in a run by R1 or R2 (a reproducibility check by a
session of the same model family, not independent verification).

| card | programs |
|---|---|
| `card_levels.md` | `src/levels/gen.py`, `run.py`, `ver.c`, `merge2.py`; `tests/ver_test/` |
| `card_mkgraph.md` | `src/cells/mkgraph.py` with `src/lib/` |
| `card_rig.md` | `src/cells/rig.cpp`, `tests/rounding/` |
| `card_propagation.md` | `src/cells/prop.py`, `levels.py`, `cell.py`, `mkfinal.py` |
| `card_checks.md` | `src/cells/check_small.py`, `src/cells/verifier/`, `src/levels/checks/` |
| `card_matrix_elements.md` | `src/matrix_elements/`, `tests/sign_test/`, `tests/matrix_elements/` |
| `card_final_check.md` | `src/final_check/`, `tools/export_exact.py`, `tools/compare.py` |

Cards for the second tier and for the abstract lemmas, as posted in round 3 by session H6, are in
`second_tier/statement_cards_round3/`.
