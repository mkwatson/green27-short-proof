# Pascal slices and colored trails

**PROVED · Green’s Problem 27.** Let \(\varnothing\ne A\subseteq\mathbb Z/p\mathbb Z\), with \(p\) prime. Suppose each sum \(a+b\) in \(A+A\), including a double, has a second representation by a different unordered pair in \(A\). Then \(\log p=O(\sqrt{|A|})\). Hence the minimum size for odd primes satisfies \(m(p)\gg(\log p)^2\). Singletons fail. For \(p\ge3\) the full group works by taking a first summand outside \(\{a,b\}\).

All claims below are **PROVED**. Write \(sB\) for an \(s\)-fold sumset, \(0B=\{0\}\), \(B^\pm=\{0\}\cup B\cup(-B)\), and use natural logarithms. We count sums by the endpoints of colored trails. A cover at several scales supplies the edges. Comparing packing numbers limits how often each difference is needed.

## 1. One reduction for two rectangles

**PROVED · Slice lemma.** Suppose every pair in a nonempty rectangle \(U\times V\) has a different *ordered* representation in it. If \(k\ge1\), \(L\) is a positive integer and \(|k(U\cup V)|\le L^k\), then \(p\le |k(U\cup V)|^{L+1}\).

Pass to such a subrectangle \(B\times C\) with \(|B|\) minimal. Fix \(u\in B\). For \(x\in aB+bC\) let
\[
 S_{a,b}(x)=\{z\in aB:x-z\in bC\}.
\]
If no representation uses \(u\) on the left, then \(|S_{a,b}(x)|\ge\binom{a+b}{a}\). Induct on \(a+b\), the axes being immediate. Let \(X\subsetneq B\) and \(Y\subseteq C\) be the possible individual letters on the two sides. Both are nonempty. Some \((v,w)\in X\times Y\) has no second representation there by minimality. Hence \(v,w\) cannot occur together, since replacing them in a representation of \(x\) would put their alternatives in \(X,Y\). Consequently
\[
 v+S_{a-1,b}(x-v),\qquad S_{a,b-1}(x-w)
\]
are disjoint subsets of \(S_{a,b}(x)\). An overlap would splice a left side using \(v\) to a right side using \(w\). Both subproblems still exclude \(u\), proving the claim by Pascal’s identity.

Take \(a=k,\ b=Lk\). The binomial coefficient is at least \((L+1)^k\) by the product formula, whereas every slice has size at most \(L^k\). So every sum uses \(u\) in some representation. Replacing it by a fixed other element of \(B\), which exists by the rectangle hypothesis, translates \(kB+LkC\) into itself by a nonzero residue. This residue generates the group. Hence \(p=|kB+LkC|\le|(L+1)(k(U\cup V))|\le|k(U\cup V)|^{L+1}\).

Put \(n=|A|,\ K=\lceil\sqrt n\rceil\). An *exit* from \(U\times V\subseteq A^2\) is a sum from it also represented in \(A\) outside the rectangle in both orders. Without an exit each alternative can be ordered inside the rectangle, so the lemma applies. If both sides also have size below \(K\), counting multisets gives \(|K(U\cup V)|\le\binom{3K}K\le8^K\), so \(\log p\le9K\log 8\). So assume all such nonempty rectangles have exits. For \(A\times A\) it suffices to prove \(\log|KA|=O(K)\), since then we can take \(L\) constant.

## 2. Count by endpoints

**PROVED · Induction.** Translate so \(0\in A\), preserving exits and sumset sizes. We prove \(E(s)=\log|sA|\le Cs(2+\log(K/s))\) for \(1\le s\le K\). At a first failure \(t\), put
\[
 \lambda=n^{1/256},\qquad h=K/t,\qquad D=K^2/t=th^2.
\]
Since \(E(t)\le t\log n\), taking \(C\ge400\) gives \(h\le\lambda^2\), \(t\ge\lambda^{126}\), \(D\le2\lambda^{130}\). Increasing \(C\) handles bounded \(n\). For \(1\le k\le t\), induction and \(\log(t/k)\le2(\sqrt{t/k}-1)\) give \(E(k)\le\sqrt{k/t}\,E(t)\).

**PROVED · Trail count.** Let \(0\in B\subseteq A,\ Z\subseteq B-B\), and \(P=-P\ni0\). For integers \(k,d\ge1\) with \(kd\ge|B|\), suppose every list in \(Z\) admits one symmetric \(R\ni0\), with at most \(m_1\) nonzero letters, such that for at least half its positions \(z\), the graph on \(B\)
\[
                       z=\pm(a-b)+e,\qquad e\in P+8R
\]
needs at least \(d\) vertices to meet all edges. Allow loops. For integers \(N,\ell\ge0\) with \(2(7/8)^\ell N\le k\) and \(L=(2^{\ell+1}-2)N\), some \(R_*\ni0\) of size at most \(1+\ell m_1\) satisfies
\[
                 |NZ|\le 2|kB|^{2(\ell+1)^2}|LP|\,|(8L)R_*|.                 \tag{1}
\]

Give any \(s>0\) qualifying positions distinct colors, each on all its edges. While more than \(s/2\) remain, peel vertices seeing at most \(r=\lfloor s/(2k)\rfloor\) remaining colors in the current graph. Charging each deleted vertex once per color seen costs at most \(r|B|\le sd/2\). Deleting all vertices would cover every remaining color, costing more. In the surviving graph take \(r+1\) successive edges of fresh colors, possible at every step. Remove these colors and restore the vertices. This uses at least \(s/2\) colors in at most \(k\) trails since \(k(r+1)>s/2\).

Fix a direction and error witnessing each used edge. Traverse each trail in the direction agreeing with at least half its edges. For a backward edge use \(z=-z+2z\). For instance, with zero errors \(a\to b\leftarrow c\to d\) gives \((b-a)+(b-c)+(d-c)=(d-a)+2(b-c)\). The signed differences telescope to endpoints in \(kB-kB\). Pay the signed errors, retaining unused terms and doubled backward terms. At least \(s/4\) positions disappear.

Take one length-\(N\) list per sum in \(NZ\). Choose \(R\) on all live positions together, then cancel separately in each list and each class of equal coefficients \(2^j,\ 0\le j\le i\), in round \(i=0,\ldots,\ell-1\). At least \(1/8\) of all live positions disappear per round. After \(\ell\) rounds at least half the sums have at most \(k\) live terms. Including this cleanup, each of the at most \((\ell+1)^2\) round and class combinations contributes a fixed multiple of \(kB-kB\), with at most \(|kB|^2\) choices since \(Z\subseteq B-B\) and \(0\in B\). The error mass is at most \(\sum_{i<\ell}2^{i+1}N=L\). Take \(R_*\) to be the union of the common choices with zero. Padding puts the errors in \(LP+(8L)R_*\). Multiply the counts and double for the discarded sums to obtain (1).

## 3. Control all displacements at once

**PROVED · Stable cover.** A set is cheap if its elements use \(O(\lambda^{118})\) common signed letters with total coefficient mass \(\exp(O(\log^2 n))\). Polynomially many copies still use that alphabet and mass bound. Even \(O(\log n)\) such sets cost \(O(\lambda^{118}\log^3 n)=o(t)\) in log cardinality by counting coefficients.

Start with centers \(S=A\), marks \(P=\{0\}\) and \(r=1\), maintaining \(A\subseteq S+E_0\) with \(E_0=r(P-P)\). Write \(M=|S|,\ \rho=2n+3,\ g=2\rho+3,\ d_0=\lceil \lambda^{138}\rceil\). For \(L\subseteq A\) put
\[
     R(L)=\rho E_0+((P\cup L)-(P\cup L)).
\]
While possible, add \(|L|\le2M/d_0\) marks to \(P\) and delete at least \(M/1024\) centers, each within \(2R(L)\) of a retained one. Multiply \(r\) by \(g\). Coverage persists since \(r(1+2\rho)+2\le gr\). Geometric decay gives \(O(\log n)\) steps and \(|P|=O(1+n/d_0)\). Hence \(P_0=8gE_0\) is cheap.

**PROVED · Uniform exception.** At termination let \(H(L)\) consist of centers within \(R(L)\) of another center. Maximize \(|H(L)|\) subject to \(d_0|L|\le2|H(L)|\). Take a maximal \(V\subseteq S\) with distinct points separated by differences outside \(2R(L)\). It covers \(S\) at radius \(2R(L)\), so \(|V|>1023M/1024\). The clusters \(S\cap(v+R(L))\), \(v\in V\), are disjoint. Each contains at least two points if we count points outside \(H(L)\) twice. Thus \(2|V|\le2M-|H(L)|\), giving \(|H(L)|<M/512\).

Adjoining \(i,u\in S\) to \(L\) exposes at most \(d_0\) new centers. A larger gain would preserve the budget and beat the maximum. Thus outside the fixed set \(B_*=H(L)\), at most \(d_0\) centers \(y\) have \(y-v\in u-i+\rho E_0\) for some \(v\in S\setminus\{y\}\).

Take a maximal \(T\subseteq S\) separated by differences outside \(2\rho E_0\). Then \(|T|>1023M/1024\) by stability, and \(A\subseteq T+P_0\). The balls \(B_i(s)=A\cap(i+sE_0)\) for \(i\in T\) are disjoint at radius \(\rho\). Designate the centers with \(|B_i(\rho)|\ge K\) as roots. There are at most \(K\) of them. If \(|T|\le4K\), make all of \(T\) roots. The remaining inputs \(I\) are empty or satisfy \(m=|I|\ge K,\ M\le3m\).

**PROVED · Rows.** For \(i\in I\) choose even \(0\le l\le2n\) with \(B_i(l)=B_i(l+2)\) by nesting. For every partner \(y\in I\setminus\{i\}\) there is an exit from \(B_i(l)\times B_y(1)\). Neither output belongs to \(B_y(1)\), since then the other belongs to \(B_i(l+2)\). Replacing the outputs by centers within \(E_0\) therefore gives at least one solution to
\[
                i+y=u+v+e,\quad u,v\in S\setminus\{y\},\quad e\in\rho E_0.      \tag{2}
\]
In this row the output sum determines \(y\), since equal sums put the partner difference in \(2\rho E_0\).

Before choosing any solutions, put
\[
 A_i(u)=\{y\in I\setminus\{i\}:i-u\in v-y+\rho E_0\text{ for some }v\in S\setminus\{y\}\}.
\]
This includes every partner for which \(u\) can occur in (2). The uniform bound gives \(|A_i(u)\setminus B_*|\le d_0\), with \(|B_*|<3m/512\) when rows exist.

## 4. Choose centers by one optimization

**PROVED · Neighborhoods.** Let \(W=2^J\ge1024\) be a constant to be fixed later. Use \(J\le j<H\) where \(2^{H-1}\le \lambda^{10}<2^H\), writing \(q=2^j\). Take \(n\) large enough that \(J<H\). For \(z\in S-S\), let \(\nu(z)\) be the minimum vertex cover size on \(S\cup\{0\}\) for edges \(z=\pm(a-b)+e,\ e\in P_0\). Put
\[
 F_j=\{z:\nu(z)\ge\lfloor qD/8\rfloor\}^{\pm},\qquad
 N_j(i)=S\cap(i-F_j).
\]
Both families decrease with \(j\). For every \(u\in S\) we have \(|A_i(u)|\le 2\nu(i-u)\). Indeed choose one witness \(v\) per \(y\in A_i(u)\). Equal witnesses would put the partner difference in \(2\rho E_0\). Thus each vertex meets at most two occurrences of the edges \(\{v,y\}\). In particular \(|A_i(u)|>qD\) implies \(u\in N_j(i)\).

For \(I\ne\varnothing\), choose sets \(C_j\subseteq S\) maximizing
\[
 D\sum_j 2^{-j}|U_j|-m\sum_j2^{-3j}|C_j|,
 \qquad U_j=\bigcup_{k\le j}\ \bigcup_{y\in C_k} N_k(y).
\]
Since \(|U_j|\le3m\), comparison with empty choices gives \(\sum_j2^{-3j}|C_j|\le6D\). If \(u\in N_j(i)\cap N_k(y)\) for \(i\in I,\ k\le j,\ y\in C_k\), then \(i-y=(i-u)-(y-u)\in2F_k\) by nesting. Call an input covered if such an intersection occurs. Every remaining input \(i\) satisfies
\[
                     Dq^2|N_j(i)|\le m\quad\text{for all }j,
\]
since \(N_j(i)\cap U_j=\varnothing\). Adding \(i\) to \(C_j\) costs \(m/q^3\) and earns at least \(D|N_j(i)|/q\) at this level alone.

**PROVED · One capped sum.** For each remaining input put
\[
             P_j=\sum_{u\in N_J(i)}\min\{|A_i(u)|,2^jD\}.
\]
We have \(P_J\le m/W\). Raising the cap changes only terms with \(|A_i(u)|>qD\), hence only those in \(N_j(i)\). Thus \(P_{j+1}-P_j\le qD|N_j(i)|\le m/q\), giving \(P_H\le3m/W\).

Discard partners in \(B_*\) or any \(A_i(u)\) with \(u\in N_J(i)\). Since \(2^HD\ge2^HK\ge d_0\), the discarded partners outside \(B_*\) number at most \(P_H\). This costs at most \(m/32\) partners altogether. Among those retained, each \(u\) is possible for at most \(H_0=\lfloor WD\rfloor+1\) partners. Indeed if \(|A_i(u)|>WD\) none survive for \(u\).

Let \(X\) be the signed set of remaining inputs, including zero. Add all roots to every \(C_j\), starting with empty choices if \(I=\varnothing\). Since \(6Dq^3+4K\le10Dq^3\) and \(A\subseteq T+P_0\),
\[
 |C_j|\le10Dq^3,\qquad
 A\subseteq (X+P_0)\ \cup\ \bigcup_j(C_j+2F_j+P_0).                         \tag{3}
\]

## 5. Supply the edges

**PROVED · Selection.** Let \(m,r\ge1\). Consider rows of distinct ordered pairs. Rows may repeat. The first alphabet has size at most \(3m\) and each first letter occurs at most \(H_0\) times per row. Suppose in each row every set of fewer than \(r\) second letters misses at least \(m/16\) pairs. A first letter reaches all second letters paired with it. Then \(O(r+H_0)\) first letters reach \(r\) distinct second letters in at least three quarters of the rows.

Score each row by the number reached, capped at \(r+H_0\). For a failing row, summing score increments over all single choices counts each missed pair since the cap cannot interfere. While more than a quarter fail, averaging gives a choice gaining at least \(1/192\) times the row count. This proves the bound. Likewise, sets of size at least \(r\) on \(M\) letters can be hit in three quarters of the rows by \(O(M/r)\) choices, scoring one per row hit.

**PROVED · The two applications of (1).** Use
\[
        k=\lfloor64t/q\rfloor+1,\qquad d=4(\lfloor m'/k\rfloor+1).
\]
Since \(128\le q\le \lambda^{10}\le t\), for \(t\le m'\le n\) we have \(64\le k\le t,\ 4m'\le kd\le8m'\) and \(8dt\le qm'\). For \(Z=F_j\) take \(B=A,\ m'=n,\ P=P_0,\ R=\{0\}\). Enlarging \(S\cup\{0\}\) to \(A\) preserves all edges, so the definition of \(F_j\) suffices since \(d\le\lfloor qD/8\rfloor\). Zero has every loop.

For \(Z=X\) use \(q=W,\ m'=m\ge t,\ B=S\cup\{0\},\ P=2P_0\), omitting \(X=\{0\}\). Then \(d\le m\le|B|\le kd\). We show \(m_1=O(H_0)\) suffices. Choose any solution of (2) for each retained partner in each remaining row. The output pairs are distinct within a row and each coordinate has multiplicities at most \(H_0\). For each nonzero list entry choose a row with that input up to sign, allowing repeats. Use reversal for negatives and loops for zeros.

Suppose each row can order its two columns so that every set of fewer than \(2d\) second letters misses at least \(m/4\) pairs. Since \(d\le H_0\), select \(O(H_0)\) first letters \(u\) reaching \(2d\) distinct \(v\)'s in three quarters of the rows. In each successful row take one partner per reached \(v\). These yield \(2d\) edge occurrences \(i=v-y+u+e\), with each vertex meeting at most two.

Otherwise in one row \(i_0\) two sets of fewer than \(2d\) letters, one per column, each miss fewer than \(m/4\) pairs. Mark \(i_0\) and both sets. At least \(m/4\) partners have both outputs marked, so each is three signed marks plus an error. At least \(m/8\) of these partners survive in every remaining row, even after losing the diagonal and \(m/32\) discards.

Restrict to these partners and take \(r=\lfloor m/(16H_0)\rfloor+1\). Fewer than \(r\) second letters cover at most \(m/16\) pairs per row. Select to reach \(r\), then hit the reached sets. Both selections cost \(O(H_0)\) since \(m\le H_0^2\) and \(M/r\le3m/r=O(H_0)\). At least \((3/4)^2>1/2\) of the rows have a pair with both outputs marked. By (2) their input is five signed marks plus two errors, so every loop works. In both cases take \(R\) to be the signed marks.

## 6. Compare packing numbers

**PROVED · Weighted cover.** There are cheap errors \(P_*\supseteq P_0\), a set \(Q\) and nonnegative integers \(n_j\) with
\[
            A\subseteq Q+P_*+2X+\sum_j n_jF_j,\qquad
            |Q|\le3D,\quad n_j\le(2^j)^b.                                \tag{4}
\]
Here \(b\) is absolute, independent of \(J\). We allow more copies of \(F_j\) for larger \(j\), where the trails need fewer endpoints.

Place \(C_j\) at level \(j+1\), zero at level zero, and leave gaps empty. Let \(T_i\) denote level \(i\). Write \(Y=\bigcup_i T_i\subseteq A\). By (3) and geometric summation, \(U=|Y|=O(D\lambda^{30})\). The original balls have decreasing radii
\[
 Z_{j+1}=P_0+2F_{\max(J,j)}\quad(0\le j<H),\qquad Z_0=Z_1+X.
\]
The balls \(z+Z_i,\ z\in T_i\), cover \(A\) by (3).

For symmetric \(E\ni0\) let \(p_j(E)\) be the largest size of a subset \(T\subseteq Y\) with differences of distinct points outside \(E\), avoiding
\[
 G_j(E)=\bigcup_{i\le j}(T_i+2Z_i+E).
\]
Maintain \(A\subseteq(Y+E)\cup\bigcup_{i\le j}(T_i+Z_i)\). Initially \(j=H,\ E=\{0\}\) and \(p_H(E)=0\). Dropping level \(j+1\) and taking \(E'=2(E+2Z_{j+1})\) preserves coverage and gives
\[
 p_j(E')\le p_{j+1}(E)+|T_{j+1}|.
\]
Indeed a new packing has at most one point in each released translate of \(E+2Z_{j+1}\). The rest form an old packing.

**PROVED · Contraction at fixed level.** Take a largest packing \(T\), put \(R=2E\), and for marks \(P\subseteq Y\) put \(L=4R+2P^\pm\). Say \(x\in T\) is hit if it lies in \(G_j(R+L)\) or within \(L\) of another point of \(T\). In particular, being within \(L\) of a center in \(G_j(R)\) suffices. Hits persist as marks are added.

With no marks, unhit points have disjoint nonempty balls \(Q_x=A\cap(x+R)\), since \(Y\subseteq A\) and \(2R\subseteq4R\). At most \(K\) have size at least \(K\). Let \(B\) index the smaller unhit balls. For any \(x,y\in B\), use an exit from \(Q_x\times Q_y\). Cover its outputs by balls centered at \(u,v\), either original through level \(j\), or of radius \(R\) at points in \(T\) or \(Y\cap G_j(R)\). This suffices since maximality gives \(Y\setminus G_j(E)\subseteq T+E\).

Order the centers so marking \(v\) and either input hits the other.

* With two radius-\(R\) balls, \(x+y-u-v\in4R\). If \(u=x\), then \(v\ne y\) by exit, already hitting \(y\). Likewise \(u\ne y\). Thus marking \(v,x\) puts \(y\) within \(L\) of \(u\), and conversely.
* Otherwise let \(u\in T_i\) have the lowest original index used. Then \(x+y-u-v\in4R+2Z_i\) by nesting. Marking \(v,x\) puts \(y\) in \(G_j(R+L)\), and similarly with \(x,y\) exchanged.

**PROVED · Choosing marks.** Put \(a=|B|,\ r=\lceil\sqrt U\rceil\). For \(a>0\) let \(D_x(P)\) consist of the \(v\in Y\) for which \(P\cup\{v\}\) hits \(x\). Maximize
\[
 F(P)=\sum_{x\in B}\big(\min(r,|D_x(P)|)+r\,\mathbf{1}_{x\text{ hit}}\big)
 \quad\text{subject to}\quad a|P|\le32F(P).
\]
Thus \(|P|\le64r\), and adding \(b\) marks gains at most \(ab/32\), since a larger gain would preserve feasibility. Each new hit in \(B\) gains at least \(r\). Summing over all single additions from \(Y\) gives \(r\sum_{x\in B\text{ unhit}}|D_x(P)|\le aU/32\le ar^2/32\).

If fewer than \(a/4\) are hit, more than \(a/2\) unhit \(x\) have \(|D_x(P)|<r\). For each such \(x\), adding \(\{x\}\cup D_x(P)\) hits at most \(a/32\) new points. For each still unhit \(y\in B\), the witness \(v\) above lies outside \(D_x(P)\), yet belongs to \(D_x(P\cup\{y\})\). So adding just \(y\) to \(P\) raises the score at \(x\) by at least one. There are more than \(a/2\) such \(y\) for each of these \(x\). Summing over all single additions from \(B\), the gains exceed \(a^2/4\), contradicting the bound \(a^2/32\).

**PROVED · Counting clusters.** Including initial hits, at least \((|T|-K)/4\) points are hit, also when \(B\) is empty. Take \(E'=2(R+L)\). For each point \(w\) of a largest new packing, the cluster \(T\cap(w+R+L)\) contains a point \(x\) within \(E\) of \(w\) by maximality. If hit, \(x\) cannot lie in \(G_j(R+L)\) since \(w\notin G_j(E')\), so its neighbor also belongs to the cluster. The clusters are disjoint by separation. Counting unhit points twice as in §3 gives
\[
 2p_j(E')+\#\{\text{hits}\}\le2p_j(E).
\]
Thus the excess \((p_j(E)-2K)_+\) falls to at most \(15/16\) of its old value.

After each level drop do 128 such comparisons. Write \(e_j\) for the resulting excess at level \(j\). Since \(256(15/16)^{128}\le1\), we have \(256e_j\le e_{j+1}+|T_{j+1}|\). Starting with \(e_H=0\) gives
\[
 p_0(E)\le 2K+\sum_{i=1}^H |T_i|/256^i\le2K+D/4
\]
by (3) and \(\sum_{j\ge0}10\cdot 8^j/256^{j+1}=10/248\). Take \(Q=T\cup\{0\}\) for a final packing of maximum size. Then \(|Q|\le3D\) and \(A\subseteq Q+2E+2Z_0\), since every point of \(Y\) lies in \(T+E\) or \(G_0(E)=2Z_0+E\).

There are \(O(H\sqrt U)=O(\lambda^{80}\log n)\) marks. Each comparison has \(E'\subseteq32(E+P^\pm)\), so the coefficient of \(Z_i\) is at most \(2(4\cdot32^{128})^i\). Thus marks and \(P_0\) stay cheap. Only \(Z_0\) uses \(X\), and \(F_j\) occurs only for \(i\le j+1\), so its coefficient is at most \(2^{O(j)}\) with an absolute constant. This proves (4).

## 7. Add the costs

**PROVED · Conclusion.** Use (1) for \(N=n_jt\) at each scale and \(N=2t\) at \(J\) for \(X\). Take an integer \(b\ge2\) as in (4) and \(\ell=8(b+2)j\). Then \(2(7/8)^\ell N\le2t/q^2\le k\) since \((7/8)^8\le1/2\), and \(L\) is polynomial in \(n\). By §2 and \(k\le65t/q\) each endpoint cost is at most
\[
                 2(\ell+1)^2E(k)\le C_b(j+1)^2\,2^{-j/2}E(t).
\]
Fix \(J\) so these coefficients sum to at most \(1/4\) for \(j\ge J\). The extra application for \(X\) costs at most another quarter.

The sums \(tP_*\), \(LP_0\) or \(2LP_0\) at each application, and factors of two cost \(o(t)\) altogether. Only \(X\) needs auxiliary letters, with \(|R_*|=O_J(D)\) and \(L=O_J(t)\). Padding to a fixed multiple of \(t\), both \(tQ\) and \((8L)R_*\) cost \(O_J(t(1+\log h))\) in the logarithm by \(D=th^2\) and the multiset bound \(\binom{m+s}s\le(e(1+m/s))^s\), obtained by bounding a term in \((1+s/(m+s))^{m+s}\le e^s\). Taking \(t\) copies of (4) now gives
\[
                      E(t)\le\tfrac12 E(t)+O_J(t(1+\log h)).
\]
Choose \(C\) larger than twice the implied constant and large enough for bounded \(n\). This contradicts the first failure. Hence \(E(K)\le2CK\). With \(L=8+\lceil e^{2C}\rceil\), both cases of §1 give \(\log p\le(L+1)K\log L\). Since \(K\le2\sqrt n\), we can take \(c=(2(L+1)\log L)^{-2}\). \(\square\)
