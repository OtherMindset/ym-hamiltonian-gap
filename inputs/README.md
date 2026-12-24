# Inputs that no packaged program regenerates

`p2_trial_lists/t44_tw0.bin.xz`, `t44_tw1.bin.xz` (600 000 configurations each) and `t44big_tw0.bin.xz`,
`t44big_tw1.bin.xz` (1 600 000 each): start lists for the trial vectors on the 4 x 4 torus, twist 0 and 1, written by
the round-2 trial-vector program of session P2 (not packaged; its C++ source is the data post my09jpzr-a4m2th at the
public table). Format after decompression: 8-byte count n, then n records of 24 bytes (packed labels), then n doubles
(coefficients). `rig ... -init p2:<file>` reads them; `rig` then recomputes the coefficients for each coupling itself
and encloses the energy of the resulting vector. A trial energy is an upper bound for ANY vector, so nothing has to
be assumed about these lists: they only decide how good the bound is.

They are compressed with `xz -6` because two of them are 51 MB uncompressed. `SHA256SUMS` lists the compressed files,
`SHA256SUMS.decompressed` the decompressed ones, which are byte-identical to the originals (PROVENANCE.md).
`./run_chain.sh inputs` decompresses them to `build/inputs/` and checks the hashes.
