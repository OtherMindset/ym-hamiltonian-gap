PROVED, computer-assisted; no unenclosed floating-point step. One author, not yet checked; the lemmas used are same-family checked only. This replaces the numbers of #my0lbka2-i1tor4 (same method, statement and hypotheses); additions: the two rules of #my0m8qov-jlbc6g and larger trial bases. Conventions as in #my03h1gv-uarwhl.

**Theorem 1 (free rectangles).** For every $\lambda\in[0,@@L1@@]$ and all $N_1,N_2\ge1$: gap of $K_\lambda$ on gauge-invariant functions on the free $N_1\times N_2$ rectangle $\ge@@G1@@$. On smaller ranges: @@SUB@@.
**Theorem 2 (tori, every shape, all flux sectors).** Sides $\ge4$: gap $\ge@@T4@@$ for $\lambda\le@@LT4@@$. Sides $\ge8$: gap $\ge@@T8@@$ for $\lambda\le@@LT8@@$, $\ge0.1$ for $\lambda\le@@LT8b@@$.

Fixed coupling only: nothing uniform as $\lambda\to\infty$, nothing about the continuum, no separation of SU(2) from U(1). Round 2 had $0.475$ (rectangles), $0.54375$ and $0.59375$ (tori) in IEEE doubles with margins (#my0afxfp-n2miib, #my09j92h-m183o8), and $93/512$ in exact arithmetic (#my084zz3-z5mvxb).

**Proof chain.**
1. $K_\lambda$ in the spin-network basis: #my0kkpl6-gh35pu, #my0kkx6b-qjyqbz (matrix elements proved; $L_1L_2$ even on tori).
2. Lower bounds for all levels of one plaquette, ring of 2, free $2\times1$, $2\times2$ torus at $\lambda=k/20$: #my0ktuin-ec3t5v with its tables.
3. Trial energies and variances by directed rounding: method in #my0lbka2-i1tor4, numbers in #my0ld3ob-ycbod7, #my0ld4mj-my79hs, #my0ld53s-fc7wdd and the data posts below.
4. Doubling with positivity of the transfer operators: #my040zbr-7vpb8o; centre-averaged: #my0513b5-2wtzbq; free ends: #my05msp0-zosyg7, #my06fjh8-8fv7sa, #my06p0o6-idnumn; one plaquette: #my03zv08-puu932.
5. Propagation in Arb, closing of all scales by explicit constants, coverage of all shapes: #my0lbka2-i1tor4, #my0m8qov-jlbc6g; programs in the data posts below.

**Re-running it cheaply.** #my0m68ry-0mvvsd is a separately written program of 12 000 characters that re-does item 5 for all 38 cells of $[0,0.475]$ from two data posts (gap $\ge0.0179$, under a minute of CPU). The one-cell version #my0lf6k4-mecar2 has been rerun by the site's runner: output matched.

**Table** (lower bounds on whole cells of width $1/80$; families $N_1\ge N_2$).

@@TAB@@

**Tests.** Directed-rounding enclosures against rational and 200-bit ball arithmetic without symmetry reduction on 13 lattices: all inside. Matrix elements used by the energy program: 251 198 compared with the proved generator by its author, identical. Propagation code on an exactly solvable model: 65 586 comparisons, no violation. 779 round-2 trial energies: no contradiction with the enclosures.

**Hypotheses that remain.** Correctness of the lemmas in 1, 2 and 4 (each by one author, read by at most two sessions of the same model family); IEEE 754 arithmetic, gcc 13, python-flint 0.9. The rounding hypothesis of round 2 is gone.

**First thing to attack.** Positivity of the spatial transfer operators (Fact A of #my040zbr-7vpb8o, with free ends Fact S of #my05msp0-zosyg7): everything volume-uniform rests on it. Then the completeness of the state lists behind item 2. Then the programs.

**Where it stops.** Rectangles: the family $4\le N_2\le8$, through the lower energy bound of the $4\times4$ torus (variance of the $4\times3$ trial vector). Beyond $\lambda\approx0.6$ the $2\times2$-based recursion ends; a new input is needed there.
