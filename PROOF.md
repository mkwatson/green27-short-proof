# Coincidences in finite sumsets

**PROVED · The finite law.** Let \(P\) be the least prime dividing the order of a nontrivial finite abelian group \(G\). A nonempty \(A\subseteq G\) meets quota \((h,k)\) if every total in \(hA\) has at least \(k\) representations by multisets of \(h\) members of \(A\). Repetitions are allowed and the input counts. Let \(M_{h,k}(G)\) denote the least such size when it exists. For \(h,k\ge2\) put
\[
 B_d(h)=\frac{(dh)!}{(d!)^h h!},\qquad D=\min\{d\ge1:B_d(h)\ge k\}.
\]
Here \(B_d(h)\) counts partitions of \(dh\) positions into \(h\) unordered blocks of size \(d\). Fixing the last \(h-2\) blocks gives \(B_d(h)\ge\binom{2d}d/2\), so the minimum exists.

Call a nonempty rectangle \(U\times V\) *closed* if every point has another ordered pair there with the same sum. Fix a sufficiently large absolute \(C\). Write \(w=w(G)\) for the least positive integer \(s\) admitting a closed rectangle with \(\log|s(U\cup V)|\le 2Cs\). All logarithms are natural. For every qualifying set of size \(n\), this minimum exists. For every \(\beta>1/D\), with \(N=\max(4,n)\),
\[
 \log P\le c_0 w,\qquad
 w\le\min\{T_h(n),\,C_{h,k,\beta}N^\beta\log^4(2N)\},
 \qquad T_h(n)=
 \begin{cases}\lceil\sqrt n\rceil&h=2,\\ n^h&h>2.\end{cases}
\]
Here \(c_0=2C(1+\lceil e^{2C}\rceil)\). Conversely for all sufficiently large \(P\) there is a qualifying set of size \(O_{h,k}((\log P)^D)\).

**PROVED · Corollaries.** For fixed \(0<\epsilon<D\), choose \(1/D<\beta<1/(D-\epsilon)\). Since \(n\) grows with \(P\), absorption of the constant and logarithms gives
\((\log P)^{D-\epsilon}\le M_{h,k}(G)\ll_{h,k}(\log P)^D\)
uniformly for large \(P\). A singleton suffices for \(k\le1\). For \(h\le1<k\) there is no such set.

At \((2,2)\), \(D=2\). A second unordered representation is precisely Green's condition, including for doubles. The square-root term gives \(\log P\le2c_0\sqrt n\) directly. Thus \(m(p)\ge(2c_0)^{-2}(\log p)^2\) for every odd prime. Singletons fail and the full group works by choosing a first letter outside the input pair. This recovers the lower bound of Zecheng Li for Green's Problem 27.

The proof uses the same obstruction at two scales. In a small offset ball without a closed rectangle, a single selector preserves the entire quota (§2). For pairs, the same absence forces exits from small rectangles (§5). Both arguments use the colored trail in §3.

## 1. Constructing the upper witness

In a subgroup of order \(P\), identify residues with integers modulo \(P\). Fix an integer \(m>B_D(h)+h\). Take \(q=\lfloor P/2^l\rfloor\) with \(2m+1\le q<4m+2\). Let \(C_1\) consist of \([-q-m,q+m]\) and intervals of radius \(m\) about \(z=\pm\lfloor P/2^i\rfloor\), \(0\le i\le l\). Every \(2x\), \(x\in C_1\), has \(2m+1\) or more first summands in \(C_1\). For \(|x|\le q\) use \(x\pm v\), \(|v|\le m\). Otherwise \(x=z+u\), \(|u|\le m\), and \(2z\) differs from some center \(z'\) by at most one. Pair \(z'+v\) with the remainder of size at most \(3m+1\).

Take \(A=DC_1\), of size \(O_{h,k}((\log P)^D)\). Write a total using \(Dh\) core letters. If all \(D\)-subsets have different sums, their partitions give \(B_D(h)\) different multisets. Otherwise replace one of two equal-sum subsets by the other, creating a repeated letter. Put its two copies in different blocks. Varying their sum-preserving split gives at least \(2m+1\) values of the first block, hence at least \(m\) unordered output pairs with the other blocks fixed. Adding the fixed multiset preserves distinctness, so this suffices.

## 2. Closed rectangles and a selector

**Pascal slices.** Start from a closed \(U\times V\). Choose a closed subrectangle \(B\times F\) minimizing \(|B|\). Fix \(u\in B\). If \(x\in aB+bF\) has no expression using \(u\) on the left, then
\[
 |S_{a,b}(x)|\ge\binom{a+b}{a},\qquad S_{a,b}(x)=aB\cap(x-bF).
\]
Induct from the axes. The possible individual left and right letters form nonempty sets \(X\subsetneq B,Y\subseteq F\). By minimality some \((v,z)\in X\times Y\) is unique there. They cannot occur together, since their alternative would then belong to \(X\times Y\). Thus \(v+S_{a-1,b}(x-v)\) and \(S_{a,b-1}(x-z)\) are disjoint inside the slice. Overlap would splice the two letters together. Both slices still exclude \(u\), giving Pascal's recursion.

For a witness at \(s\), set \(L=\lceil e^{2C}\rceil\), \(a=s,b=Ls\). By the product formula the binomial is at least \((L+1)^s\), exceeding \(|sB|\). So each total uses \(u\) in some expression. Closure forces \(|B|>1\). Replacing \(u\) by another fixed member of \(B\) translates \(sB+LsF\) into itself. This nonzero translation has order at least \(P\), giving \(P\le |s(U\cup V)|^{L+1}\).

The rectangle \(A\times hA\) is closed. Given \((a,t)\), some representation of \(t\) contains a letter different from \(a\). Exchange them. For sides of size at most \(s\), counting multisets gives \(|s(U\cup V)|\le\binom{3s}s\le8^s\). Thus \(w\le n^h\).

**The selector.** Write \(E^\pm=\{0\}\cup E\cup(-E)\), \([r]E=rE^\pm\). Here \(rE\) denotes an \(r\)-fold sumset and \(0E=\{0\}\). For \(n\ge4\), assign each \(x\in A\) a representative \(\pi x\in R\subseteq A\) with \(x-\pi x\in E,\ 0\in E,\ |E|\le n\). Suppose
\[
                         1+\log|[n^{2h+1}]E|<w.                         \tag{1}
\]
No closed rectangle has both sides in \([n^{h+1}]E\), for otherwise \(s=w-1\) is positive, \(s\le n^h\), and the \(s\)-fold sum of the two sides’ union lies in \([n^{2h+1}]E\). By (1) its logarithmic size is below \(s\), contradicting minimality. Join totals in \(hA\) differing by \([4]E\). In any component \(S\ni s_0\) consider
\[
 X=\left\{\sum_{i\in\pi A}(f(i)-i): f(i)\in A,\ \pi f(i)=i\right\},\qquad Y=S-s_0 .
\]
The first uses at most \(n\) offsets, the second at most \(4|hA|\le n^{h+1}\) along a simple path. Choose a unique ordered split from \(X\times Y\), given by \(f,t-s_0\). For any letter \(x\) in *any* representation of \(t\), replacing \(x\) by \(f(\pi x)\) stays in \(S\). Changing the selector at \(\pi x\) to \(x\) compensates exactly. Uniqueness forces \(x=f(\pi x)\).

Thus one function reverses projection on all those multisets. Projecting one letter at a time stays in \(S\), so every component contains at least \(k\) different representative multisets. Cycle these within each component. The first \(k\) shifts of any input give distinct outputs with sum errors in \([n^{h+1}]E\). Order the outputs arbitrarily but consistently. Each fixed shift recovers the input up to order. Call this a table.

## 3. One trail argument

On weighted vertices of total weight \(W\), let each of \(s\) colors have edges requiring vertex cover weight at least \(d\). Loops are allowed. If \(rW<sd\) for an integer \(r\ge0\), peel vertices seeing at most \(r\) colors. Charge a deleted vertex its weight once per color still incident to it, costing at most \(rW\) in total. Deleting everything would cover every color. In the remaining graph walk \(r+1\) edges of fresh colors. For edges labeled \(z=\pm(a-b)+e\), orient this trail to agree with at least half the labels. The signed sum over the trail telescopes to the endpoint difference up to signed errors. To recover the unsigned sum add twice each backward label.

**Merging representatives.** Fix \(1/D<b<\alpha<\beta\), \(\delta=(\beta-\alpha)/2\), and put \(m=|R|\). We claim some \(F\subseteq R-R\) joins \(\gg mn^{-\delta}\) labels to different partners by differences in \(F\), with fixed \(c\) and
\[
        [n^4]F\subseteq Z+[n^c]E,\qquad \log|Z|\ll n^\alpha\log^2(2n).       \tag{2}
\]
This proves the required width estimate. Keep isolated vertices and the smaller side of a spanning forest bipartition on the rest. Move deleted labels to neighbors retained, taking actual new offsets \(E'\subseteq E+F^\pm\). Starting at \(R=A,E=\{0\}\), within \(O(n^\delta\log(2n))\) moves (1) must fail, since a table cannot have just one label. Writing \(H_E(a)=\log|[n^a]E|\), we have
\[
              H_{E'}(a)\le H_E(a+c+2)+(a+1)\log|Z|.
\]
Indeed expand signed coefficients on \(F\) in base \(n\). Each digit uses at most \(n|F|\le n^3\) terms so (2) costs one translate. The scaled errors and old offsets fit the indicated radius. Iterate backwards from \(a=2h+1\). The sum of the digit counts is quadratic in the number of steps, giving \(w\ll n^{\alpha+2\delta}\log^4(2n)\). Bounded \(n\) uses \(w\le n^h\).

**Links.** Put \(K=\lceil m^\alpha\rceil\). A label \(x\) links to \(y\ne x\) at test \((r,c_1)\) if there is a finite nonempty sample, allowing repeats, of
\[
        x-y=\sum_{i=1}^r P_i-\sum_{i=1}^r N_i+e,\quad P_i,N_i\in R,\quad e\in J=[n^{c_1}]E,
\]
where any \(s\) prescribed letters on either side separately have frequency at most \((K/m)^s\). All directions at one fixed test satisfy the cover in (2). For \(r=0\) this is immediate.

For \(r\ge1\) use states of \(r\) lists of \(K\) independent uniform labels, scored by their sum. For each direction choose a uniform record, replacing one random entry per list by its negative-side letter in one state and its positive-side letter in the other, using the same positions and background. Each marginal density against uniform has second moment at most \(2^r\). Indeed for two independent insertions agreeing in position on precisely \(s\) lists the density product averages to \(m^s\) times the probability of matching those letters. The positions cost at most \(K^{-s}\), so each subset contributes at most one. A vertex cover on scores meets at least half the mass on one side. By Cauchy-Schwarz it therefore has uniform weight at least \(\rho=1/(4\cdot2^r)\).

Choose maximal \(B\) among these directions with different subset sums separated outside \([L]J,\ L=2n^{4r}\). Two directions in \(B\) cannot share a raw word pair since they would differ by \([2]J\), so \(2|B|\le L\). Four-color \(B\) arbitrarily. In a largest class use the trail argument, with directions as edge colors and \(r\) there replaced by \(\lfloor\rho|B|/8\rfloor\). For \(B\ne\varnothing\) this gives at least \(\rho|B|/16\) forward edges.

Record both endpoint states, the class and the coloring altered to \(00\) on backward edges and \(10\) or \(11\) on forward edges, storing a bit on each. Two equal records forbid opposite uses. Thus the union of the first forward and second backward sets and the reverse union have no internal repetitions. Their sums differ by \([L]J\), so they agree. Disjointness within each trail recovers both marked sets, the coloring and bits. For the minimum forward count \(q\), counting gives \(2^q\le4m^{2Kr}\). Hence \(|B|\ll_r K\log(2n)\). Maximality writes every direction as a signed subset sum up to \([L]J\). Counting coefficients up to \(n^4\) proves (2)'s cover with \(c=c_1+4r+6\).

## 4. Why the number of partitions appears

If the merge claim fails, take tables with \(m\to\infty\) and fewer than \(m^{1-\delta}\) linked labels at every fixed test eventually. Indeed otherwise finitely many tests suffice, since \(m\le n\). Bounded \(m\) uses \(F=R-R\) and coefficient counting.

**Ranks.** By the exponent of a positive count \(N\) we mean the limit of \(\log N/\log m\) along a fixed free ultrafilter. For polynomially many records of fixed length, write \(N_U,D_U\) for the support size and largest fibre of projection \(U\). Regularize by keeping a largest class grouped by the dyadic sizes of all original projection fibres. There are polylogarithmically many classes. Each new \(N_UD_U\) lies between the retained count and twice the original count. Thus at size \(m^{d_0+o(1)}\) these factors have exponents \(H(U),d_0-H(U)\), preserved by any restriction of unchanged size exponent. Rank is submodular since
\[
           |\mathcal R|^2\le N_U N_V D_{U\cap V}D_{U\cup V}.
\]
Within each intersection fibre multiply the bounds from its maximum size and from its two local supports times \(D_{U\cup V}\). Sum square roots by Cauchy-Schwarz. Single labels have rank at most one. Write \(H(Y|X)=H(XY)-H(X)\), \(I(X:Y)=H(Y)-H(Y|X)\).

An expansion is a regular system of labels with \(z\simeq\sum L-\sum F_z\), up to \([n^{O(1)}]E\). The positive list \(L\) and the list \((z,F_z)\) have the same length and each has full rank, meaning rank equal to length. Start with \(L=(z)\) ranging over \(R\). Take \(h\) independent copies, append the full table row on the roots and regularize. Old ranks add across copies by the product bounds on support and largest fibre. The roots and outputs together form \(M\) of rank \(h\), since outputs are determined by roots. Each output tuple recovers roots up to permutation, so adjoining the output tuple to the old negatives gives the same full rank as adjoining the roots. Hence every output letter is an expansion on the concatenated positives, using all old negatives and its \(h-1\) companions as negatives.

Score \(g_z(S)=I(z:L_S)-b|S|\). The row score \(G(S)=I(M:L_S)-b|S|\) adds the input scores on the copies. For one output tuple \((y_i)\), \(U=\bigcup S_i\),
\[
 \sum_i g_{y_i}(S_i)+b\big(\sum_i|S_i|-|U|\big)\le G(U),\qquad
 g_z(S)-g_z(S\cap B)\le G(S\cup B)-G(B)
\]
for any output \(z\). The first follows by independence of the tuple and conditional subadditivity given \(L_U\). For the second, extra positions have full rank before conditioning and conditioning on \(M,L_B\) can only reduce their rank compared with conditioning on \(z,L_{S\cap B}\). Likewise \(G\) is supermodular.

Fix \(0<e<b\) with \(b+16e<\alpha\). Say \(z\) matches \(S\) when
\[
 G(S)-g_z(S)\le10e,\qquad H(L_J|z,L_S)\ge(1-b)|J|-6e\quad(J\cap S=\varnothing).
\]
We show below that outputs matching the same set agree after restriction of unchanged exponent. Thus the infimum \(f\) of expansion maxima is at least \(e/h\). Otherwise the product has \(G\le e\), every output matches the empty set, and all \(k\) multisets coincide.

Choose the least \(d\) allowing expansion maximum tending to \(f\) and score tending to \(f\) on \(d\) positions. It exists with \(1\le d<D\), since positive scores require \(b|S|<1\). Consequently for sufficiently small \(a>0\), a maximum \(\le f+a\) and score \(\ge f-2a\) require at least \(d\) positions, by finite pigeonhole. Take \((1+2h)a\le e\). Use a witnessing expansion within \(a/h\) of both targets. Its copies give \(B\) of size \(hd\) with \(G(B)\ge hf-a\) and \(G\le hf+a\) everywhere.

Maximize each output score. The maxima lie in \([f,f+a]\) by the first inequality. Intersect the maximizing sets with \(B\), losing at most \(2a\) each by the second. Each retains at least \(d\) positions. Overlap costs at least \(b>e\), so each tuple partitions \(B\) equally. Supermodularity gives \(\sum G(S_i)\le G(B)\), hence each information loss is at most \(e\). Adding positions improves individual scores by at most \(3a\), giving the conditional bound. All slots therefore match their blocks. Restrict successively over finitely many slot pairs. Each partition then determines a single unordered output, even if different blocks give the same letter. This contradicts \(k>B_d(h)\).

**Cancellation.** If outputs \(x,y\) matching \(S\) disagree on at least half the records along the ultrafilter, retain those. Write \(Q=L_S,\ T=L_{S^c}\) and set \(A_1=H(xQ), A_2=H(yQ), A_3=H(xyQ), a_0=H(xy)\). Form triples \((w,u,v)\) agreeing on \(xQ\) between \(w,u\) and on \(yQ\) between \(w,v\). Their count has exponent \(D_0=3d_0-A_1-A_2\) by the fibre bounds. For the lower estimate at least half the base records have both fibres at least a quarter of their averages. The \(x\)-multiplicity exponent is at most \(D_0-1\). Cancellation gives
\[
 x(w)-y(w)\simeq\sum(T(u),F_y(v))-\sum(T(v),F_x(u)).
\]
Fix endpoints and prescribe \(s\) letters of \(T(u)\), \(t\) of \(F_y(v)\). Choose \(v\) first, then \(w\) with \(Q\) now fixed, then \(u\). The exponents sum to at most
\[
 (d_0-1-t)+(d_0-A_3)+(d_0-A_1-(1-b)s+6e)
 \le D_0-a_0-(1-b-16e)(s+t)
\]
for \(s+t>0\), since \(a_0-A_3-1+A_2=I(xy:Q)-I(y:Q)\le10e\). Reverse roles for the other side. Delete triples with \(x\) already linked at this test, losing at most exponent \(D_0-\delta\). There are at most \(m^{a_0+o(1)}\) endpoint pairs. A largest remaining endpoint fibre has exponent at least \(D_0-a_0\). Dividing the prescription counts by this fibre size gives at most \((\lceil m^\alpha\rceil/m)^{s+t}\) for each nonempty prescription, since \(b+16e<\alpha\). This links a retained \(x\), a contradiction. Thus restriction to equality preserves every rank. This finishes (2).

## 5. The square-root scale

Now assume \(h=2\). The letters \(D,k,P\) below denote local parameters. Set \(K=\lceil\sqrt n\rceil\). An exit from \(U\times V\subseteq A^2\) represents one of its sums outside in both orders. Without an exit the quota makes the rectangle closed. If both sides have size below \(K\) and are nonempty, this gives \(w\le K\). Assume all such rectangles have exits. It suffices to prove \(\log|KA|\le2CK\), since \(A^2\) itself is closed.

Translate to \(0\in A\). At a first failure \(t\le K\) of \(E(s)=\log|sA|\le Cs(2+\log(K/s))\), put
\[
 \lambda=n^{1/256},\qquad u=K/t,\qquad D=K^2/t=tu^2.
\]
From \(E(t)\le t\log n\) and \(C\ge400\) we get \(u\le\lambda^2,\ t\ge\lambda^{126},\ D\le2\lambda^{130}\). Taking \(C\) large handles bounded \(n\). Induction and \(\log x\le2(\sqrt x-1)\) give \(E(k)\le\sqrt{k/t}\,E(t)\) for \(1\le k\le t\).

**Batching trails.** For \(0\in B\subseteq A,\ Z\subseteq B-B\), let \(P=-P\ni0,\ kd\ge|B|\), \(k,d\) positive integers. Suppose for any list from \(Z\) one can choose a common symmetric \(R\ni0\), with \(\le m_1\) nonzero letters, so at least half the entries \(z\) give edges \(z=\pm(a-b)+e,\ e\in P+8R\) on \(B\) requiring at least \(d\) covering vertices. If \(2(7/8)^\ell N\le k,\ L=(2^{\ell+1}-2)N\), then for some \(|R_*|\le1+\ell m_1\)
\[
             |NZ|\le2|kB|^{2(\ell+1)^2}|LP|\,|(8L)R_*|.                  \tag{3}
\]
Indeed give \(s>0\) successful positions distinct colors. While more than half remain apply §3 with unit weights and \(r=\lfloor s/(2k)\rfloor\), deleting used colors. At most \(k\) trails consume half. Telescope, retaining doubled backward terms. At least a quarter disappear.

Take one list per sum. Each round choose \(R\) on all live entries together, then telescope separately per list and coefficient \(2^j\). Live count falls by a factor at most \(7/8\). After \(\ell\) rounds at least half the sums have \(\le k\) terms left. Each round and coefficient contributes a multiple of \(kB-kB\), including cleanup, with at most \((\ell+1)^2\) combinations. Error mass is at most \(\sum_{i<\ell}2^{i+1}N=L\). Union the chosen alphabets with zero to obtain (3).

## 6. Finding the directions

Call errors cheap if they use \(O(\lambda^{118})\) common letters with signed coefficient mass \(\exp(O(\log^2 n))\). Even \(O(\log n)\) such sets with polynomial multiplicities cost \(O(\lambda^{118}\log^3 n)=o(t)\) in log cardinality.

Start with centers \(S=A\), marks \(P=\{0\}\), \(r=1\), maintaining \(A\subseteq S+E_0,\ E_0=r(P-P)\). Write \(M=|S|,\ \rho=2n+3,\ g=2\rho+3,\ d_0=\lceil\lambda^{138}\rceil\), and \(R(L)=\rho E_0+(P\cup L)-(P\cup L)\). While possible add \(|L|\le2M/d_0\) marks from \(A\), deleting at least \(M/1024\) centers within \(2R(L)\) of survivors. Multiply \(r\) by \(g\), preserving coverage as \(r(1+2\rho)+2\le gr\). Geometric decay gives \(O(\log n)\) steps and \(O(1+n/d_0)\) marks, so \(P_0=8gE_0\) is cheap.

Let \(H(L)\) be centers within \(R(L)\) of another. Maximize \(|H(L)|\) subject to \(d_0|L|\le2|H(L)|\). A maximal \(2R(L)\)-separated subset of \(S\) has size \(>1023M/1024\) by termination. Its disjoint \(R(L)\)-balls each count at least two centers if those outside \(H(L)\) count twice. Hence \(|B_*|<M/512\) for \(B_*=H(L)\). Adding any two centers to \(L\) exposes at most \(d_0\) new ones by optimality.

Take maximal \(T\subseteq S\) separated outside \(2\rho E_0\), likewise of size \(>1023M/1024\). Then \(A\subseteq T+P_0\). The balls \(B_i(s)=A\cap(i+sE_0)\) for \(i\in T\) are disjoint at radius \(\rho\). Make those of size at least \(K\) roots, or all centers in \(T\) if \(|T|\le4K\). Remaining inputs \(I\) are empty or \(m=|I|\ge K,\ M\le3m\).

For each input \(i\) choose even \(l\le2n\) with \(B_i(l)=B_i(l+2)\) by nesting. For \(y\in I\setminus\{i\}\) exit \(B_i(l)\times B_y(1)\). Neither output lies in \(B_y(1)\), since the other would belong to \(B_i(l+2)\). Replacing outputs by centers within \(E_0\) gives
\[
          i+y=v+w+e,\qquad v,w\in S\setminus\{y\},\quad e\in\rho E_0.       \tag{4}
\]
The error uses at most \(l+3\le\rho\) offsets. In each row \(i\), the output sum determines \(y\) by separation. Let \(A_i(v)\) be all partners allowing \(v\) in (4). Then \(|A_i(v)\setminus B_*|\le d_0\) by adjoining \(i,v\) to \(L\).

**A single optimization.** Use \(J\le j<H,\ q=2^j,\ W=2^J\ge1024,\ 2^{H-1}\le\lambda^{10}<2^H\), with \(J\) fixed later. For \(z\in S-S\) let \(\nu(z)\) be the minimum vertex cover size for \(z=\pm(a-b)+e,\ e\in P_0\) on \(S\cup\{0\}\). Put
\[
 F_j=\{z:\nu(z)\ge\lfloor qD/8\rfloor\}^{\pm},\qquad N_j(i)=S\cap(i-F_j).
\]
Choosing one witness \(w\) per partner in \(A_i(v)\) gives distinct witnesses by separation. Each vertex meets at most two edges \(\{w,y\}\), so \(|A_i(v)|\le2\nu(i-v)\).

If \(I\ne\varnothing\) maximize over \(C_j\subseteq S\)
\[
 D\sum_j2^{-j}|U_j|-m\sum_j2^{-3j}|C_j|,\qquad
 U_j=\bigcup_{a\le j}\bigcup_{z\in C_a}N_a(z).
\]
Comparison with empty choices gives \(\sum 2^{-3j}|C_j|\le6D\). If \(N_j(i)\) meets \(N_a(z)\) as above, \(i\in z+2F_a\) by nesting. Otherwise adding \(i\) at level \(j\) shows \(Dq^2|N_j(i)|\le m\) for each remaining input.

For such \(i\), the sum of \(\min(|A_i(v)|,qD)\) over \(N_J(i)\) starts at most \(m/W\). Doubling the cap changes only terms in \(N_j(i)\), gaining at most \(m/q\). The final sum at \(H\) is \(\le3m/W\). Discard \(B_*\) and all partners permitting \(v\in N_J(i)\). Outside \(B_*\) the cap covers each cost since \(2^HD\ge d_0\). Total discards are \(\le m/32\), and each letter remains possible for at most \(H_0=\lfloor WD\rfloor+1\) partners.

Let \(X\) be the remaining inputs with signs and zero. Add roots to each \(C_j\), starting empty if necessary. Then
\[
 |C_j|\le10Dq^3,\qquad A\subseteq(X+P_0)\cup\bigcup_j(C_j+2F_j+P_0).         \tag{5}
\]

## 7. Supplying the edges

For (3) use \(k=\lfloor64t/q\rfloor+1,\ d=4(\lfloor m'/k\rfloor+1)\). Since \(128\le q\le\lambda^{10}\le t\), for \(t\le m'\le n\) we get \(k\le t,\ 4m'\le kd\le8m',\ 8dt\le qm'\). For \(Z=F_j\) take \(B=A,\ m'=n,\ P=P_0,\ R=\{0\}\). Then \(d\le\lfloor qD/8\rfloor\) and zero has all loops.

For \(Z=X\ne\{0\}\) take \(q=W,\ m'=m,\ B=S\cup\{0\},\ P=2P_0\), so \(d\le m\le|B|\le kd\). We need \(O(H_0)\) auxiliary letters. For each nonzero list entry take its row up to sign, allowing repeats, with one solution of (4) per retained partner. The ordered pairs are distinct. Each letter occurs at most \(H_0\) times per column in a row. We seek marks that work on many rows simultaneously, even if no single column is well spread.

Suppose in every row any set of fewer than \(r\) second letters misses at least \(m/16\) pairs. Then \(O(r+H_0)\) first letters reach \(r\) distinct second letters in three quarters of the rows. Score each by the number reached capped at \(r+H_0\). Call a row failing until it reaches the target. Summing its increments over single additions counts each missed pair. Indeed a single addition reaches at most \(H_0\) new letters, so the cap does not truncate the gain on a failing row. While a quarter fail, some addition on the alphabet of size \(\le3m\) gains at least \(1/192\) per row on average. Likewise \(O(M/r)\) choices hit sets of size \(r\) on \(M\) letters in three quarters of rows, scoring one per hit.

If each row can order columns so any set of fewer than \(2d\) second letters misses at least \(m/4\) pairs, select \(O(H_0)\) first letters reaching \(2d\), since \(d\le H_0\). Each successful row gives \(2d\) edges \(i=w-y+v+e\) with \(v\) selected, taking one partner per reached \(w\). Each vertex meets at most two since both the \(w\)’s and the \(y\)’s are distinct. Thus any cover needs \(d\) vertices.

Otherwise in some row \(i_0\) fewer than \(2d\) letters in each column separately miss fewer than \(m/4\) pairs. Mark these letters and \(i_0\). Excluding the diagonal, discards and the two groups of missed pairs leaves at least \(m/4\) partners. Each is three signed marks plus an error by (4), and at least \(m/8\) of these survive in each row. Restrict to them. Fewer than \(r=\lfloor m/(16H_0)\rfloor+1\) second letters cover at most \(m/16\) pairs. Select to reach \(r\), then hit the reached sets. Both cost \(O(H_0)\) since \(m\le H_0^2,\ M/r=O(H_0)\). In at least \((3/4)^2>1/2\) of rows both outputs of some pair are marked. Their input is five signed marks plus two errors, giving every loop. Take signed marks with zero as \(R\) in either case. Reverse edges for negative inputs and use every loop for zeros.

## 8. Reducing the number of centers

We claim for cheap \(P_*\supseteq P_0\) and absolute \(b\) independent of \(J\) that
\[
 A\subseteq Q+P_*+2X+\sum_j n_jF_j,\qquad |Q|\le3D,\quad n_j\le2^{bj}.      \tag{6}
\]
Put \(T_0=\{0\},\ T_{j+1}=C_j\), intervening levels empty. Their union \(Y\subseteq A\) has size \(U=O(D\lambda^{30})\). Use the nested radii \(Z_{j+1}=P_0+2F_{\max(J,j)}\) for \(0\le j<H\), \(Z_0=Z_1+X\).

For symmetric \(E\ni0\) let \(p_j(E)\) be the largest size of a packing in \(Y\) separated outside \(E\), avoiding \(G_j(E)=\bigcup_{i\le j}(T_i+2Z_i+E)\). Maintain
\(A\subseteq(Y+E)\cup\bigcup_{i\le j}(T_i+Z_i)\).
Initially \(j=H,\ E=\{0\},\ p_H(E)=0\) by (5). We drop levels one by one, contracting after each drop to absorb the released centers. Dropping level \(j+1\) with \(E'=2(E+2Z_{j+1})\) preserves coverage and gives \(p_j(E')\le p_{j+1}(E)+|T_{j+1}|\). At most one new packing point lies in each released translate of \(E+2Z_{j+1}\), leaving an old packing.

**Contraction.** At fixed level take a largest packing \(T\), \(R=2E\), marks \(P\subseteq Y\), \(L=4R+2P^\pm\). A point of \(T\) is hit if in \(G_j(R+L)\) or within \(L\) of another point of \(T\). With no marks, unhit points have disjoint nonempty balls \(Q_x=A\cap(x+R)\), at most \(K\) of size \(\ge K\). Let \(B\) index the smaller ones.

For \(x,y\in B\) exit \(Q_x\times Q_y\). Cover the outputs at original centers through level \(j\) or at radius \(R\) about points of \(T\) or \(Y\cap G_j(R)\). This suffices by maximality. Order the two centers \(u,v\) so marking \(v\) and either input hits the other. Indeed with two radius-\(R\) balls, \(x+y-u-v\in4R\). If \(u=x\), exit gives \(v\ne y\), already hitting \(y\), impossible. Likewise \(u\ne y\). Marking \(v,x\) brings \(y\) within \(L\) of \(u\), and conversely. Otherwise take \(u\) at the lowest original level \(i\) used. The discrepancy lies in \(4R+2Z_i\), giving a hit through \(G_j(R+L)\).

Put \(a=|B|,\ r=\lceil\sqrt U\rceil\). If \(a>0\), let \(D_x(P)\) be the marks in \(Y\) whose addition hits \(x\). Maximize
\[
 F(P)=\sum_{x\in B}\big(\min(r,|D_x(P)|)+r\,\mathbf{1}_{x\text{ hit}}\big)
 \quad\text{subject to}\quad a|P|\le32F(P).
\]
Thus \(|P|\le64r\), and adding \(l\) marks gains at most \(al/32\) by optimality. Each new hit gains at least \(r\). Summing over single additions gives \(r\sum_{x\text{ unhit in }B}|D_x(P)|\le aU/32\).

If fewer than \(a/4\) are hit, more than half are unhit with \(|D_x(P)|<r\). For each such \(x\), adjoining \(\{x\}\cup D_x(P)\) hits at most \(a/32\) new points by the gain bound. For every still unhit \(y\in B\), the witness \(v\) above lies outside \(D_x(P)\) yet belongs to \(D_x(P\cup\{y\})\). So adding just \(y\) to \(P\) raises the score at \(x\). There are more than \(a/2\) such \(y\) per \(x\), contradicting total single-addition gain over \(B\) at most \(a^2/32\).

Including initial hits gives at least \((|T|-K)/4\) hits, also for \(a=0\). Put \(E'=2(R+L)\). For each point \(w\) of a largest new packing the cluster \(T\cap(w+R+L)\) contains some \(x\) within \(E\) by maximality. If hit, \(x\notin G_j(R+L)\) since \(w\notin G_j(E')\), so its neighbor also belongs. Clusters are disjoint. Counting unhit points twice gives \(2p_j(E')+\#\text{hits}\le2p_j(E)\). Thus \((p_j(E)-2K)_+\) contracts by \(15/16\).

After each level drop make 128 contractions. The excess can increase by at most the number of centers dropped, then falls by a factor at least 256. Since \(256(15/16)^{128}\le1\),
\[
 p_0(E)\le2K+\sum_{i=1}^H |T_i|/256^i\le2K+D/4
\]
by (5) and \(\sum_{j\ge0}10\cdot8^j/256^{j+1}=10/248\). A final largest packing with zero adjoined gives \(|Q|\le3D,\ A\subseteq Q+2E+2Z_0\). There are \(O(H\sqrt U)=O(\lambda^{80}\log n)\) marks. Each contraction has \(E'\subseteq32(E+P^\pm)\), so each \(Z_i\) has coefficient at most \(2(4\cdot32^{128})^i\). Marks and \(P_0\) remain cheap. Only \(Z_0\) uses \(X\), and \(F_j\) occurs only for \(i\le j+1\), proving (6).

## 9. Closing the induction

Take \(t\) copies of (6). Use (3) at \(N=n_jt\) and at \(N=2t\) for \(X\) at level \(J\). Take integral \(b\ge2\) and \(\ell=8(b+2)j\). Then \(2(7/8)^\ell N\le2t/q^2\le k\), and \(L\) is polynomial. Since \(k\le65t/q\), each endpoint cost is
\[
       2(\ell+1)^2 E(k)\le C_b(j+1)^2 2^{-j/2} E(t).
\]
Fix \(J\) so the tail coefficients sum to at most \(1/4\), allowing another quarter for \(X\). Cheap errors and factors of two cost \(o(t)\). Only \(X\) needs auxiliary letters, with \(|R_*|=O_J(D),\ L=O_J(t)\). Both \(tQ\) and \((8L)R_*\) cost \(O_J(t(1+\log u))\) by \(D=tu^2\) and \(\binom{m+s}s\le(e(1+m/s))^s\). Hence
\(E(t)\le E(t)/2+O_J(t(1+\log u))\).
Choosing \(C\) sufficiently large precludes this first failure, proving \(w\le K\) and completing the law. \(\square\)

