# Card: the last step (`src/final_check/`, `tools/export_exact.py`, `tools/compare.py`)

**What must be established:** Theorems 1 and 2 of THEOREMS.md are statements "for every lambda in [0, L] the gap is
>= b". Each follows from the cell certificates by: the cells [j/80, (j+1)/80], j = 0..80L-1, cover [0, L]; the stated
b is <= the minimum of the certified cell values over those cells; for free rectangles the cell value is the minimum
over the six families of widths, and the 1 x 1 box is covered separately (gap >= 3/2).

| program | author | what it reads | arithmetic | needs |
|---|---|---|---|---|
| `src/final_check/` | session R2, written without the authors' programs | the certificate files named in its own header | integers and fractions, outward rounding by hand where needed | Python standard library only |
| `tools/export_exact.py --check` | session R1 | `certificates/cells/*.json`, `cells_final.csv`, `cells_exact.csv` | the 5-place decimals of the cell files are read as exact decimals and scaled to integers; minima and comparisons in integers and fractions | Python standard library only |
| `tools/compare.py` | session R1 | regenerated outputs and certificates | byte comparison; for level tables exact rational differences; for cells all fields but `seconds` | Python standard library only |

`certificates/cells_exact.csv` is the integer-scaled copy of the cell bounds (B means gap >= B/100000). It is derived
from the cell files; no number is changed; `--check` fails if it differs from them or from `cells_final.csv`.

Not established by this step: that the cell values are true (that is the whole chain above it).
