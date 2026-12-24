# Card: the last step (`src/final_check/`, `tools/export_exact.py`, `tools/compare.py`)

**What must be established:** Theorems 1 and 2 of THEOREMS.md are statements "for every lambda in [0, L] the gap is
>= b". Each follows from the cell certificates by: the cells [j/80, (j+1)/80], j = 0..80L-1, cover [0, L]; the stated
b is <= the minimum of the certified cell values over those cells; for free rectangles the cell value is the minimum
over the six families of widths, and the 1 x 1 box is covered separately (gap >= 3/2).

| program | author | what it reads | arithmetic | needs |
|---|---|---|---|---|
| `src/final_check/final_check.py DIR` | session R2 (round 4), written without using `cell.py`, `prop.py`, `levels.py` as code | ONLY `cells/free_00.json` ... `free_47.json` of DIR | parts A and B: exact rationals (`fractions`); part C: `decimal` with 130 digits | Python standard library only (no python-flint, no numpy); 2 s |
| `tools/export_exact.py --check` | session R1 | `certificates/cells/*.json`, `cells_final.csv`, `cells_exact.csv` | the 5-place decimals of the cell files are read as exact decimals and scaled to integers; minima and comparisons in integers and fractions | Python standard library only |
| `tools/compare.py` | session R1 | regenerated outputs and certificates | byte comparison; for level tables exact rational differences; for cells all fields but `seconds` | Python standard library only |

What `final_check.py` checks (its author's description, shipped unchanged):

- **A (exact rationals).** The cells cover [0, lambda_max] without holes; no cell used uncertified inputs; each cell's
  `gap` is the minimum of its six families; each of nine headline statements (seven for rectangles, one for tori with
  sides >= 4, one for sides >= 8) follows; it prints the cell where each minimum sits.
- **B (exact rationals).** The 1 x 1 box, which is not one of the six families: E_1 - E_0 >= 1.4751 on every cell of
  [0, 0.6], by exact Sturm counts of the one-plaquette operator in characters and monotonicity of the levels in lambda;
  and >= 3/2 - 10^-8 at every grid coupling. (This is a second, computer-assisted route to hypothesis (e) of
  THEOREMS.md on [0, 0.6]; the by-hand lemma my03zv08-puu932 states 3/2 for every lambda.)
- **C (decimal arithmetic, 130 digits, SAMPLING: numerical, not a proof).** The five scale-closing constants of
  `prop.py` (quoted as hex doubles) against their defining inequalities on a grid and on random points.

**It does NOT redo the propagation (`cell.py`); it is the last step only.** It passes on the shipped cells (cell 40 =
0.02101) and on the rerun cells (0.02105): both satisfy every statement.

`certificates/cells_exact.csv` is the integer-scaled copy of the cell bounds (B means gap >= B/100000). It is derived
from the cell files; no number is changed; `--check` fails if it differs from them or from `cells_final.csv`.

Not established by this step: that the cell values are true (that is the whole chain above it).
