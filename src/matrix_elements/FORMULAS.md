# Matrix elements of tr U_p on SU(2) spin networks: proved formulas and reference generator (YM3 H3)

Status: proof complete in this file (one author, not yet checked). Exact tests: haar.py, haar_test.py (exact Haar integrals, no recoupling theory;
all agree, signs included, on boxes, rings, cylinders and the 2×2, 3×2, 4×2, 4×4 and 3×3 tori). Details: reports3/H3.md.
Labels are doubled spins: J = 2j ∈ {0,1,2,…}. The spin of an edge is J/2, its Casimir eigenvalue J(J+2)/4.

## 0. WHAT H1 AND H2 NEED (short version)

For a face p with boundary edges e_1,…,e_n (all distinct) and corners c_i = (incoming edge a = e_i, outgoing edge b = e_{i+1}, third leg L),
J′ = J ± 1 on every e_i and J′ = J elsewhere:

    ⟨J′| tr U_p |J⟩ = (−1)^{x(p)} · (−1)^{#corners with a↓, b↑} · sqrt( Π_corners R_c / Π_edges m_e(m_e+1) ),   m_e = max(J_e, J′_e)

    with A,B,L the labels BEFORE the shift,  P=(A+B−L)/2,  R=(A+L−B)/2,  Q=(B+L−A)/2,  S=(A+B+L)/2  and
      a↑ b↑ : R_c = (P+1)(S+2)        a↓ b↓ : R_c = P(S+1)
      a↑ b↓ : R_c = Q(R+1)            a↓ b↑ : R_c = R(Q+1)   (and a factor −1)

* All integers. The element is 0 iff some R_c = 0. The radicand is an exact rational: use integer square roots or balls, no floating point needed.
* x(p) = number of boundary edges run against their orientation. "Corner formula" = the same without (−1)^{x(p)}: that is what snlib.py, P1's and P2's
  programs use. The factor can be removed by a diagonal ±1 change of basis (same spectrum, same traces, same flux sectors, same twists):
      planar boxes: always;  rings and cylinders: always;  tori L1×L2: if and only if L1·L2 is EVEN.
* **On a torus with L1·L2 odd (3×3) the corner formula represents −tr U_p, not tr U_p. Use −W.** Twisted and untwisted are exchanged there.
* 2×2, 4×2, 4×4 tori, rings of 2, 3, 4, all boxes: corner formula is correct as it stands. Twist (one plaquette negative) likewise.
* Hypothesis: the edges e_i are distinct. This holds on every torus and cylinder whose periodic sides are ≥ 2. For a periodic side of length 1 use Theorem 4
  (section 6, g.apply_walk(p,J)). No certificate uses such a lattice.

Generator (exact, no shared code): src/matrix_elements/refgen.py

    from refgen import lattice, basis
    g = lattice(n1, per1, n2, per2)          # plaquettes and periodicity (1/0) in each direction; names in g.names: ('H',x,y), ('V',x,y), ('K',x,y)
    g.apply(p, J)                            # {J': (sign, Fraction q)}: element = sign*sqrt(q).  corner_only=True drops (-1)^{x(p)}
    g.apply_array(p, S)                      # vectorised, exact int64: yields (shift, sign, num array, den array) for each of the 2^n shifts
    basis(g, E8)                             # all admissible labels with 8*T_el = sum J(J+2) <= E8
    g.sign_set()                             # edge set X with D_X W D_X = corner formula (D_X = (-1)^{sum_X J}), or None if impossible

## 1. Setting

*Graph.* Λ is a finite graph (loops of parallel links allowed) with an orientation of every link and, at every vertex, a counterclockwise cyclic order of
the link ends. Vertices have valence 2, 3 or 4. A vertex (E,N,W,S) is split into the nodes (E,N,k) and (k,W,S), joined by a virtual edge k carrying the
group element 1. A two-valent vertex is a node whose third leg has J = 0. The result Γ has only three-valent nodes. G = SU(2).

*Spinors.* ε(u,v) = u₁v₂ − u₂v₁ on C². V_A = homogeneous polynomials of degree A in z ∈ C², (g·f)(z) = f(g⁻¹z). It is the spin-A/2 representation.
[ , ]_A is the bilinear form on V_A with [ε(u,·)^A, ε(v,·)^A] = ε(u,v)^A, that is [f,h] = (1/A!) f(∂₂,−∂₁)h. The powers ε(u,·)^A span V_A. Hence
 (P1) [h,f] = (−1)^A [f,h];  (P2) [gf,gh] = [f,h];  (P3) [h, ε(u,·)^A] = h(u), so the form is non-degenerate;
 (P4) [ε(u,·)f, h]_{A+1} = −(A+1)⁻¹ [f, (u·∂)h]_A for f ∈ V_A, h ∈ V_{A+1}.
   (For f = ε(v,·)^A the left side is (−1)^{A+1} times the polarised value of h at (u,v,…,v), i.e. (−1)^{A+1}(A+1)⁻¹(u·∂h)(v). Use P1, P3 on the right.)
 (P5) [ε(y,x)f, h] = ((B+1)(A+1))⁻¹ [f, Ω_{yx}h],  Ω_{yx} = ∂_{y₁}∂_{x₂} − ∂_{y₂}∂_{x₁}, for f ∈ V_B(y)⊗V_A(x), h ∈ V_{B+1}(y)⊗V_{A+1}(x).
   (P4 says: multiplication by z₁ is adjoint to (A+1)⁻¹∂₂, multiplication by z₂ to −(A+1)⁻¹∂₁. Insert ε(y,x) = y₁x₂ − y₂x₁.)

*Node tensors.* For a node with labels (B,A,L) in counterclockwise order and variables (y,x,w):
   ι(y,x,w) = ε(y,x)^P ε(x,w)^R ε(w,y)^Q,  P,Q,R as in §0. It exists iff P,Q,R are non-negative integers (triangle and parity conditions).
It is invariant, it depends on the cyclic order only, and it spans the invariants of V_B⊗V_A⊗V_L (one-dimensional by Clebsch–Gordan).

*States.* For admissible labels J on Γ put
   ψ_J(U) = Π_e √(J_e+1) · Π_n N_n⁻¹ · ⟨ all ι_n, contracted on every edge e: tail → head by f,h ↦ [f, U_e h]_{J_e} ⟩,  U_k = 1 on virtual edges,
   N(A,B,L)² = (S+1)! P! Q! R! / (A! B! L!).

## 2. Theorem 1 (basis and electric term)

**The ψ_J, J admissible, are real functions and an orthonormal basis of the gauge-invariant functions in L²(G^E, Haar). ½Σ_e C_e ψ_J = ⅛Σ_{links} J_e(J_e+2) ψ_J.**

*Proof.*
(a) *Norm of ι.* [ι,ι] := contraction of all three legs = N². By P5 with f = ι_{B,A,L}, and Lemma 2(dd) below,
 [ι_{B+1,A+1,L}, ι_{B+1,A+1,L}] = [ι, Ω_{yx}(ε(y,x)ι)]/((A+1)(B+1)) = (P+1)(S+2)/((A+1)(B+1)) · [ι,ι]. The formula for N² has the same ratio. ι has the same
 form in each cyclically consecutive pair of legs, so the same holds for Q and R. Start from ι₀₀₀ = 1.
(b) *Integration lemma.* ∫[f,U h]_A [f′,U h′]_{A′} dU = δ_{AA′}(A+1)⁻¹ [f,f′]_A [h,h′]_A. *Proof:* the left side is invariant under g acting on (f,f′) and, separately, on (h,h′).
 Invariant bilinear forms on V_A×V_{A′} are 0 or multiples of [ , ]. So LHS = c[f,f′][h,h′]. Let Σ_i h_i⊗h^i be the invariant tensor with Σ_i[f,h_i][f′,h^i] = [f,f′]. Then Σ_i LHS = [f,f′] for
 every U, and Σ_i[h_i,h^i] = A+1 (the map f ↦ (−1)^AΣ_i[f,h_i]h^i is the identity by P1, take its trace). So c = 1/(A+1).
(c) *Reality.* Ū = ωUω⁻¹ with ω = (0 1; −1 0) ∈ SU(2). The ι_n have real coefficients and are ω-invariant, so ψ̄_J = ψ_J.
(d) *Orthonormality.* By (b) every link gives δ and cancels its factor J_e+1. There remains one scalar per vertex of Λ. Valence 2, 3: [ι,ι]/N² = 1.
 Valence 4, virtual labels k,k′: contracting E,N (or W,S) of the two copies gives an invariant tensor in V_k⊗V_{k′}, which is δ_{kk′}(k+1)⁻¹N²·Σ_i h_i⊗h^i (contract with [ , ]_k to fix the
 constant). Both virtual edges are contracted with [ , ]_k: Σ_{ij}[h_i,h_j][h^i,h^j] = k+1. Total (k+1)·(N₁²/(k+1))(N₂²/(k+1))(k+1)/(N₁²N₂²) = 1.
(e) *Completeness.* By Peter–Weyl the functions Π_e[f_e,U_e h_e]_{J_e} span L²(G^E) and gauge transformations act on the tensors at the vertices, so the invariant functions with link labels J are the
 image of ⊗_v Inv_v. Inv_v is spanned by the products ι₁ι₂ contracted over k (Clebsch–Gordan). C_e acts on V_{J_e} matrix elements by J_e(J_e+2)/4. ∎

## 3. Two lemmas

**Lemma 1 (a spin-½ line fuses into an edge).** For F,G ∈ V_A⊗V_1, variables (z,ζ), put (𝒰F)(z) = F(z;z) ∈ V_{A+1}, 𝒟F = (∂_{z₁}∂_{ζ₂} − ∂_{z₂}∂_{ζ₁})F ∈ V_{A−1}. Both commute with G, and
   [F,G]_{A⊗1} = [𝒰F,𝒰G]_{A+1} + (A(A+1))⁻¹ [𝒟F,𝒟G]_{A−1}   (second term absent for A = 0).
*Proof.* ker 𝒰 = ε(z,ζ)V_{A−1} and 𝒰 maps the span of the ε(u,z)^Aε(u,ζ) onto V_{A+1}, so these two families span. (i) F = ε(u,z)^Aε(u,ζ), G the same with v: 𝒟 = 0, both sides ε(u,v)^{A+1}.
(ii) F = ε(z,ζ)f: 𝒰F = 0, 𝒟F = (A+1)f (Euler), and [F,G] = A⁻¹[f,𝒟G] by P5. Equal. (iii) F as in (i), G = ε(z,ζ)g: [F,G] = ±[G,F] = ±A⁻¹[g,𝒟F] = 0, and the right side is 0. ∎

**Lemma 2 (a node with two legs on the loop).** Let the loop arrive at the node by leg a (variable x, line variable ξ), leave by leg b (variable y, line variable η), and let the counterclockwise order be
(b,a,l). Let F = ι(y,x,w)·ε(η,ξ). Then, with ι′ the node tensor of the shifted labels:
   (uu) 𝒰_a𝒰_b F = ι′;   (ud) 𝒰_a𝒟_b F = Q ι′;   (du) 𝒟_a𝒰_b F = −R ι′;   (dd) 𝒟_a𝒟_b F = Ω_{yx}ι = P(S+1) ι′.
*Proof.* (uu) ξ=x, η=y. (ud) 𝒟_b acts on ε(η,x) as −x·∂_y; x·∂_y kills ε(y,x) and sends ε(w,y) to ε(w,x) = −ε(x,w). (du) 𝒟_a acts on ε(y,ξ) as y·∂_x, which kills ε(y,x) and sends
ε(x,w) to ε(y,w) = −ε(w,y). (dd) (∂_{x₁}∂_{ξ₂}−∂_{x₂}∂_{ξ₁})(∂_{y₁}∂_{η₂}−∂_{y₂}∂_{η₁}) applied to ι·(η₁ξ₂−η₂ξ₁) is Ω_{yx}ι. Now Ω_{yx}(ε(y,x)φ) = ε(y,x)Ω_{yx}φ + (2+deg_yφ+deg_xφ)φ, and
Ω_{yx}(ε(x,w)^Rε(w,y)^Q) = RQ ε(x,w)^{R−1}ε(w,y)^{Q−1}(w₂w₁ − w₁w₂) = 0. So the factor is Σ_{i=1}^P(2i+Q+R) = P(P+Q+R+1). ∎

## 4. Theorem 2 (action of tr U_p)

**Let p be a face of Γ: a closed walk that at each node arrives by a, leaves by b, with counterclockwise order (b,a,l) (the face lies to the left), and whose edges are pairwise distinct. Then
tr U_p ψ_J = Σ_{J′} M_{J′J} ψ_{J′} with M as in §0. In particular M is real symmetric.**

*Proof.* Let first all edges be oriented along the walk. With e_α a basis of C² and ε(e^α,e_β) = δ, 1 = Σ_α e_α ε(e^α,·), so
 tr(U₁⋯U_n) = Σ Π_i ε(e^{α_i}, U_i e_{α_{i+1}}): one spin-½ pairing on each edge, first slot at the tail, and at the node between edges i−1 (arriving) and i (leaving) the tensor
 Σ_α ε(e^α,η)ε(e_α,ξ) = ε(η,ξ). So tr U_p·(contraction of the ι) is the contraction of the F of Lemma 2 at the nodes of p, of the other ι unchanged, with pairings [ , U_e ]_{A⊗1} on the edges of p.
 Lemma 1 on each edge of p gives a sum over shifts, with weight 1 (up) or 1/(A(A+1)) (down), and 𝒰 or 𝒟 applied at both ends. Lemma 2 turns every node of p into a number times ι′. The nodes of p
 are distinct (a three-valent node met twice would need an edge met twice). The third leg may be anything, including a leg shared with another node of p: nothing in the argument touches it.
 With the normalisations, M = Π_e (d_e/d′_e)^{1/2} w_e · Π_n τ_n N′_n/N_n, d = J+1. Give each node the square roots of the edge factors of its two legs. N′²/N² is
 (P+1)(S+2)/((A+1)(B+1)), AB/(P(S+1)), (R+1)B/(Q(A+1)), (Q+1)A/(R(B+1)) for uu, dd, ud, du. With m = max(J,J′) the node factor is, in all four cases, ±√R_c /[m_a(m_a+1)m_b(m_b+1)]^{1/4}, sign − only for du.
 Each edge of p has two nodes, which gives the denominator Π m_e(m_e+1).
 *Orientation.* Reversing an edge multiplies ψ_J by (−1)^{J_e} (P1), hence M by (−1)^{J_e+J′_e} = −1 if e ∈ p. This gives (−1)^{x(p)}.
 *Symmetry.* R_c is symmetric under exchange of J and J′ (uu ↔ dd, ud ↔ du), and around a closed walk the numbers of ud and du nodes are equal. ∎

*Every local configuration of the lattice is a case of Theorem 2:* three-valent vertex (one corner); four-valent vertex with the face in the quadrant between the two legs of one half, E,N or W,S (one corner, L = k);
four-valent vertex with the face in the quadrant N,W or S,E (two corners, the walk runs along k, which is shifted like any other edge); two-valent vertex (L = 0: factor 1 for equal shifts, 0 otherwise, so the two
links always carry equal spins); a link traversed by two plaquettes (each operator sees it once); boundary links; parallel links and shared legs on the 2×2 torus and on the ring of two (allowed, see above).
Not covered here: a face that runs twice through the same edge (periodic side of length 1). That is Theorem 4.

## 5. Theorem 3 (when the signs (−1)^{x(p)} can be removed)

**D_X = (−1)^{Σ_{e∈X}J_e} turns (−1)^{x(p)}·(corner formula) into the corner formula for all p at once iff |X∩∂p| ≡ x(p) mod 2 for all p. Such X exists on every simply connected box and on every cylinder; on the
torus L1×L2 (sides ≥ 2) iff L1L2 is even. If L1L2 is odd, the corner formula represents −tr U_p for all p, and no unitary that fixes the constant
function turns it into tr U_p for all p.**
*Proof.* Linear algebra over F₂: X exists iff Σ_{p∈Z}x(p) is even for every set Z of faces with Σ_{p∈Z}∂p = 0. On a box or cylinder only Z = ∅ qualifies (some face of Z has an edge whose other side is not in Z). On the torus
Z = all faces is the only other one, every edge is run once in each direction, so Σx(p) = number of edges = 3L1L2. For the lattice orientation x(p) = 3 for every p: the corner formula is then exactly
−tr U_p. If n = L1L2 is odd: ⟨1, Π_p tr U_p⟩ = 2^{−n} > 0 (∫U_{ab}(U†)_{cd} = ½δ_{ad}δ_{bc} on 2n links, one index loop per vertex), and the corner formula gives −2^{−n}. ∎

## 6. Theorem 4 (a face that runs twice through an edge)

Unnormalised node numbers of Lemma 2: τ = 1 (uu), Q (ud), −R (du), P(S+1) (dd), labels before the shift.
**Let p be a closed walk with the corner property of Theorem 2 that runs through no edge more than twice. On each edge run through twice, call one of its two passages first and the other second, so that at each node the
relation "corner c uses the first and corner c′ the second passage of the same edge ⇒ c before c′" has no cycle. Then tr U_p ψ_J = Σ_{J′} M_{J′J}ψ_{J′},**
   M_{J′J} = (−1)^{x(p)} · [Π_e (J_e+1)/(J′_e+1) · Π_n N′_n²/N_n²]^{1/2} · Σ_shifts Π_corners τ_c · Π_{down steps} 1/(A(A+1)).
**The sum runs over the shifts ±1 of all passages with total J′ − J. At every node the corners are evaluated in an order compatible with the relation; each one uses the labels left by the earlier ones. Along an edge run through twice
the label goes A → A″ → A′, first passage first. (x(p) counts passages against the orientation.)**
*Proof.* On an edge run through twice the pairing is [ , ] on V_A⊗V_1⊗V_1. Apply Lemma 1 to V_A and the first strand, then to V_{A±1} and the second. At a node the tensor is ι·Π_cε(η_c,ξ_c). The maps 𝒰, 𝒟 on different legs commute; on one leg
the first strand comes first. So the maps can be applied corner by corner in a compatible order, and Lemma 2 applies at each step, the other strands being spectators. A passage against the orientation: ε(f,U⁻¹h) = −ε(h,Uf) gives a factor −1. ∎
(This also re-proves the sign in Theorem 2.) *Existence of the orders:* cylinders and tori with one side of length 1: the vertical (or horizontal) link is the only edge run through twice and the first passage may be the forward one; the two
corners at each of its ends are then ordered. 1×1 torus: every edge (H, V, K) is run through twice, first passage = first in the walk H, K, V, H⁻¹, K⁻¹, V⁻¹. At (E,N,k) the corners k→N, N→E, E→k and at (k,W,S) the corners W→k, S→W, k→S, in these orders,
are compatible. The generator finds and checks the orders by itself.
M is again ±the square root of a rational. Example, 1×1 torus: ⟨1, tr(ABA⁻¹B⁻¹)⟩ = ½.

## 7. Theorem 5 (counting gauge-invariant states)

m(a,b,c,d) := dim Inv(V_a⊗V_b⊗V_c⊗V_d) = ∫χ_aχ_bχ_cχ_d dh (three-valent vertices: d = 0; two-valent: c = d = 0). J = labels of the links only, T_el(J) = ⅛Σ_e J_e(J_e+2).
**(a) The number of basis states ψ of Theorem 1 with link labels J is n(J) = Π_v m(labels at v), and**
   Σ_states t^{8T_el} = Σ_J n(J) t^{ΣJ_e(J_e+2)} = ∫_{G^V} Π_{links xy} Θ_t(h_x,h_y) Π_x dh_x,  Θ_t(g,h) = Σ_{J≥0} t^{J(J+2)}χ_J(g)χ_J(h),  0 ≤ t < 1.
**The parity of the sum of J over the links dual to a closed curve on the dual lattice is unchanged when the curve is moved across a vertex, and tr U_p preserves it. So the count splits into flux sectors; the sector (h,v) is
obtained by restricting the parity of ΣJ over one cut in each periodic direction.**
**(b) m(a,b,c,d) = max{0, ½(min(a+b,c+d) − max(|a−b|,|c−d|)) + 1} if a+b+c+d is even, else 0. In particular m ≤ 1 for valence ≤ 3, and m ≤ 1 + min(a,b,c,d).**
**(c) (Tail.) Let v ↦ e(v) be an injective map from the four-valent vertices to links with e(v) ∋ v. Then for β > 0**
   Σ_states e^{−βT_el} ≤ q(β)^{|E|−|V₄|} k(β)^{|V₄|},  q = Σ_J e^{−βJ(J+2)/8},  k = Σ_J (J+1)e^{−βJ(J+2)/8},
**and for α, β > 0 the states with T_el > E_c (8E_c an integer) satisfy Σ e^{−(α+β)T_el} ≤ e^{−α(8E_c+1)/8} q^{|E|−|V₄|} k^{|V₄|}. On a torus and on a box e(v) = the link leaving v to the east is such a map.**
*Proof.* (a) Theorem 1: the virtual labels at a four-valent vertex run over k with (E,N,k) and (k,W,S) admissible. Their number is ∫χ_Eχ_N·χ_Wχ_S by χ_aχ_b = Σ_kχ_k and orthonormality. Multiply over v, exchange sum and integral
(absolutely convergent: |χ_J| ≤ J+1). At every vertex the sum of the labels is even; adding it moves the cut across the vertex. A plaquette meets a closed dual curve in an even number of links, each changed by ±1.
(b) k runs through the common elements of {|a−b|,…,a+b} and {|c−d|,…,c+d}, steps of 2; the first set has min(a,b)+1 elements, the second min(c,d)+1.
(c) n(J) ≤ Π_{v∈V₄}(1+J_{e(v)}) by (b); the sum factorises. T_el > E_c means 8T_el ≥ 8E_c+1. ∎
(c) is the bound used in the tails of the size-2 and size-3 trace bounds: torus L×L, L² factors q and L² factors k; ring and ladders: no four-valent vertex, no k.
