theory Bivariate_Weighted_Symbols
  imports Weyl_PBW_Core "Polynomials.MPoly_Type_Class"
    "Polynomial_Interpolation.Ring_Hom_Poly" "HOL-Library.Lattice_Constructions"
begin

(* Keep the established short names for nested univariate polynomials. *)
hide_const (open) MPoly_Type.coeff MPoly_Type.coeffs MPoly_Type.degree MPoly_Type.monom MPoly_Type.smult
hide_fact (open) MPoly_Type.mult_monom MPoly_Type.mult_smult_left MPoly_Type.of_nat_monom
  MPoly_Type.smult_monom More_MPoly_Type.coeff_add More_MPoly_Type.coeff_monom
  More_MPoly_Type.coeff_monom_mult
(* Keep the established short names from HOL polynomial and carrier-ring theories. *)
hide_const (open) Ring_Hom.ring_hom
hide_fact (open) Ring_Hom.ring_hom_def Missing_Polynomial.map_poly_pCons
  Missing_Polynomial.degree_power_eq Ring_Hom_Poly.degree_map_poly

text \<open>Bivariate polynomial symbols via AFP Polynomials, universal coefficient
homomorphisms via AFP \<^verbatim>\<open>Polynomial_Interpolation\<close>, PBW symbols, partial
derivatives, and signed weighted components.\<close>

section \<open>Bivariate Polynomial\<close>

text \<open>The outer polynomial variable is Y, the inner one X. Pair (i,j)
means \<^verbatim>\<open>X^i\<close> \<^verbatim>\<open>Y^j\<close>. The ordinary multiplication here is commutative symbol
multiplication, never multiplication of polynomial operators.\<close>

type_synonym 'a bivariate = "'a poly poly"
definition biv_coeff :: "'a::field bivariate \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "biv_coeff p i j = coeff (coeff p j) i"
definition biv_monom :: "'a::field \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a bivariate" where
  "biv_monom c i j = monom (monom c i) j"
definition biv_support :: "'a::field bivariate \<Rightarrow> (nat \<times> nat) set" where
  "biv_support p = {u. biv_coeff p (fst u) (snd u) \<noteq> 0}"
definition pair_exponent :: "nat \<times> nat \<Rightarrow> bool \<Rightarrow> nat" where
  "pair_exponent u b = (if b then snd u else fst u)"
definition exponent_pair :: "(bool \<Rightarrow> nat) \<Rightarrow> nat \<times> nat" where
  "exponent_pair e = (e False, e True)"
lemma exponent_pair_inverse [simp]: "exponent_pair (pair_exponent u) = u"
  by (simp add: exponent_pair_def pair_exponent_def)
lemma pair_exponent_inverse [simp]: "pair_exponent (exponent_pair e) = e"
  by (rule ext) (simp add: exponent_pair_def pair_exponent_def split: bool.split)
lemma pair_exponent_bijective: "bij pair_exponent"
  by (rule bijI) (metis exponent_pair_inverse injI, metis pair_exponent_inverse surjI)
lemma biv_eqI:
  "(\<And>i j. biv_coeff p i j = biv_coeff q i j) \<Longrightarrow> p = q"
  unfolding biv_coeff_def by (intro poly_eqI) auto
lemma biv_coeff_zero [simp]: "biv_coeff 0 i j = 0"
  by (simp add: biv_coeff_def)
lemma biv_coeff_add [simp]: "biv_coeff (p + q) i j = biv_coeff p i j + biv_coeff q i j"
  by (simp add: biv_coeff_def)
lemma biv_coeff_diff [simp]: "biv_coeff (p - q) i j = biv_coeff p i j - biv_coeff q i j"
  by (simp add: biv_coeff_def)
lemma biv_coeff_smult [simp]:
  "biv_coeff (smult [:c:] p) i j = c * biv_coeff p i j"
  by (simp add: biv_coeff_def)
lemma biv_coeff_sum:
  "biv_coeff (\<Sum>u\<in>S. f u) i j = (\<Sum>u\<in>S. biv_coeff (f u) i j)"
  by (simp add: biv_coeff_def coeff_sum)
lemma biv_coeff_monom [simp]:
  "biv_coeff (biv_monom c a b) i j = (if i = a \<and> j = b then c else 0)"
  by (auto simp: biv_coeff_def biv_monom_def coeff_monom)
lemma biv_monom_zero [simp]: "biv_monom 0 a b = 0"
  by (simp add: biv_monom_def)
lemma biv_monom_eq_zero [simp]: "biv_monom c a b = 0 \<longleftrightarrow> c = 0"
  by (auto simp: biv_monom_def)
lemma biv_mult_monom:
  "biv_monom c a b * biv_monom d e f = biv_monom (c*d) (a+e) (b+f)"
  by (simp add: biv_monom_def mult_monom)
lemma biv_support_zero [simp]: "biv_support 0 = {}"
  by (simp add: biv_support_def)

text \<open>A sparse coefficient map uses the pair \<open>(i,j)\<close> as its key,
  with \<open>i\<close> the inner exponent and \<open>j\<close> the outer exponent.\<close>

definition biv_sparse :: "'a::field bivariate \<Rightarrow> ((nat \<times> nat) \<Rightarrow>\<^sub>0 'a)" where
  "biv_sparse p =
    (\<Sum>j\<le>degree p. \<Sum>i\<le>degree (coeff p j). Poly_Mapping.single (i,j) (biv_coeff p i j))"

lemma lookup_biv_sparse:
  "Poly_Mapping.lookup (biv_sparse p) u = biv_coeff p (fst u) (snd u)"
proof (cases u)
  case (Pair i j)
  have row:
    "(\<Sum>a\<le>degree (coeff p b).
       Poly_Mapping.lookup (Poly_Mapping.single (a,b) (biv_coeff p a b)) (i,j)) =
     (if b = j then biv_coeff p i j else 0)" for b
    by (cases "b = j") (auto simp: Poly_Mapping.lookup_single when_def biv_coeff_def coeff_eq_0)
  show ?thesis
    unfolding Pair biv_sparse_def Poly_Mapping.lookup_sum fst_conv snd_conv
    by (simp only: row; auto simp: biv_coeff_def coeff_eq_0)
qed

lemma keys_biv_sparse: "Poly_Mapping.keys (biv_sparse p) = biv_support p"
  by (auto simp: biv_support_def Poly_Mapping.in_keys_iff lookup_biv_sparse)

lemma finite_biv_support [simp]: "finite (biv_support p)"
  by (simp only: keys_biv_sparse[symmetric] Poly_Mapping.finite_keys)

lemma biv_sum_monom_coeff:
  assumes "finite S"
  shows "biv_coeff (\<Sum>u\<in>S. biv_monom (c u) (fst u) (snd u)) i j =
    (if (i,j) \<in> S then c (i,j) else 0)"
proof -
  have eq: "(i = fst u \<and> j = snd u) \<longleftrightarrow> u = (i,j)" for u by (cases u) auto
  show ?thesis using assms by (simp add: biv_coeff_sum eq sum.delta)
qed
lemma biv_reconstruct:
  "(\<Sum>u\<in>biv_support p. biv_monom (biv_coeff p (fst u) (snd u)) (fst u) (snd u)) = p"
proof (rule biv_eqI)
  fix i j
  have reconstruct:
    "(\<Sum>u\<in>biv_support p. Poly_Mapping.single u (biv_coeff p (fst u) (snd u))) = biv_sparse p"
    using MPoly_Type_Class.poly_mapping_sum_monomials[of "biv_sparse p"]
    by (simp only: keys_biv_sparse lookup_biv_sparse)
  have coefficient:
    "biv_coeff (biv_monom c (fst u) (snd u)) i j = Poly_Mapping.lookup (Poly_Mapping.single u c) (i,j)"
    for c u
    by (cases u) (auto simp: Poly_Mapping.lookup_single when_def)
  show "biv_coeff (\<Sum>u\<in>biv_support p. biv_monom (biv_coeff p (fst u) (snd u)) (fst u) (snd u)) i j =
      biv_coeff p i j"
    using arg_cong[OF reconstruct, where f="\<lambda>m. Poly_Mapping.lookup m (i,j)"]
    by (simp only: Poly_Mapping.lookup_sum lookup_biv_sparse fst_conv snd_conv biv_coeff_sum
        coefficient)
qed
lemma biv_support_sum_monom:
  assumes "finite S"
  shows "biv_support (\<Sum>u\<in>S. biv_monom (c u) (fst u) (snd u)) = {u\<in>S. c u \<noteq> 0}"
  using assms by (auto simp: biv_support_def biv_sum_monom_coeff)

section \<open>Bivariate Universal\<close>

definition coefficient_hom :: "('a::comm_ring_1 \<Rightarrow> 'b::comm_ring_1) \<Rightarrow> bool" where
  "coefficient_hom h \<longleftrightarrow> h 0 = 0 \<and> h 1 = 1 \<and>
    (\<forall>a b. h (a+b) = h a + h b) \<and> (\<forall>a b. h (a*b) = h a * h b)"

context
begin

private lemma coefficient_hom_iff_ring_hom:
  "coefficient_hom h \<longleftrightarrow> Ring_Hom.comm_ring_hom h"
proof
  assume "coefficient_hom h"
  then show "Ring_Hom.comm_ring_hom h"
    unfolding coefficient_hom_def by unfold_locales auto
next
  assume "Ring_Hom.comm_ring_hom h"
  then interpret h: Ring_Hom.comm_ring_hom h .
  show "coefficient_hom h"
    by (simp add: coefficient_hom_def h.hom_add h.hom_mult)
qed

lemma coefficient_hom_sum:
  "coefficient_hom h \<Longrightarrow> h (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. h (f i))"
proof -
  assume "coefficient_hom h"
  then interpret h: Ring_Hom.comm_ring_hom h
    by (simp only: coefficient_hom_iff_ring_hom)
  show ?thesis by (rule h.hom_sum)
qed

lemma coefficient_hom_power:
  "coefficient_hom h \<Longrightarrow> h (a^n) = h a ^ n"
proof -
  assume "coefficient_hom h"
  then interpret h: Ring_Hom.comm_ring_hom h
    by (simp only: coefficient_hom_iff_ring_hom)
  show ?thesis by (rule h.hom_power)
qed

lemma coefficient_hom_map_poly:
  "coefficient_hom h \<Longrightarrow> coefficient_hom (map_poly h)"
proof -
  assume "coefficient_hom h"
  then interpret h: Ring_Hom.comm_ring_hom h
    by (simp only: coefficient_hom_iff_ring_hom)
  interpret lifted: Ring_Hom_Poly.map_poly_comm_ring_hom h
    by unfold_locales
  show ?thesis
    by (simp add: coefficient_hom_def lifted.hom_zero lifted.hom_one lifted.hom_add lifted.hom_mult)
qed

lemma map_poly_hom_add:
  "coefficient_hom h \<Longrightarrow> map_poly h (p+q) = map_poly h p + map_poly h q"
  by (drule coefficient_hom_map_poly) (simp add: coefficient_hom_def)

lemma map_poly_hom_mult:
  assumes "coefficient_hom h"
  shows "map_poly h (p*q) = map_poly h p * map_poly h q"
  using coefficient_hom_map_poly[OF assms] by (simp add: coefficient_hom_def)

lemma coefficient_hom_poly_eval:
  "coefficient_hom (\<lambda>p. poly p x)"
  by (simp add: coefficient_hom_def poly_hom.hom_zero poly_hom.hom_one poly_hom.hom_add
      poly_hom.hom_mult)

end

lemma coefficient_hom_comp:
  "coefficient_hom f \<Longrightarrow> coefficient_hom g \<Longrightarrow> coefficient_hom (f \<circ> g)"
  by (auto simp: coefficient_hom_def)

definition biv_eval :: "('a::field \<Rightarrow> 'b::comm_ring_1) \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> 'a bivariate \<Rightarrow> 'b" where
  "biv_eval h x y p = poly (map_poly (\<lambda>q. poly (map_poly h q) x) p) y"
lemma biv_eval_hom:
  assumes "coefficient_hom h"
  shows "coefficient_hom (biv_eval h x y)"
proof -
  have inner: "coefficient_hom ((\<lambda>q. poly q x) \<circ> map_poly h)"
    by (intro coefficient_hom_comp coefficient_hom_poly_eval coefficient_hom_map_poly assms)
  have "coefficient_hom ((\<lambda>q. poly q y) \<circ> map_poly ((\<lambda>q. poly q x) \<circ> map_poly h))"
    by (intro coefficient_hom_comp coefficient_hom_poly_eval coefficient_hom_map_poly inner)
  then show ?thesis by (simp add: biv_eval_def[abs_def] comp_def)
qed
lemma biv_eval_monom:
  "coefficient_hom h \<Longrightarrow> biv_eval h x y (biv_monom c i j) = h c * x^i * y^j"
  by (simp add: biv_eval_def biv_monom_def map_poly_monom coefficient_hom_def poly_monom)
lemma biv_monom_factor:
  "biv_monom c i j = biv_monom c 0 0 * biv_monom 1 1 0 ^ i * biv_monom 1 0 1 ^ j"
  by (simp add: biv_monom_def monom_power mult_monom)
lemma biv_hom_uniqueness:
  assumes h: "coefficient_hom h" and F: "coefficient_hom F"
    and scalar: "\<And>c. F (biv_monom c 0 0) = h c"
    and X: "F (biv_monom 1 1 0) = x" and Y: "F (biv_monom 1 0 1) = y"
  shows "F = biv_eval h x y"
proof (rule ext)
  fix p
  have mon: "F (biv_monom c i j) = h c * x^i * y^j" for c i j
  proof -
    have mul: "F (a*b) = F a * F b" for a b using F by (simp add: coefficient_hom_def)
    show ?thesis by (subst biv_monom_factor)
      (simp only: mul coefficient_hom_power[OF F] scalar X Y)
  qed
  have "F p = F (\<Sum>u\<in>biv_support p. biv_monom (biv_coeff p (fst u) (snd u)) (fst u) (snd u))"
    by (simp only: biv_reconstruct)
  also have "... = (\<Sum>u\<in>biv_support p. h (biv_coeff p (fst u) (snd u)) * x^(fst u) * y^(snd u))"
    by (simp only: coefficient_hom_sum[OF F] mon)
  also have "... = biv_eval h x y (\<Sum>u\<in>biv_support p. biv_monom (biv_coeff p (fst u) (snd u)) (fst u) (snd u))"
    by (simp only: coefficient_hom_sum[OF biv_eval_hom[OF h]] biv_eval_monom[OF h])
  also have "... = biv_eval h x y p" by (simp only: biv_reconstruct)
  finally show "F p = biv_eval h x y p" .
qed

lemma biv_universal_property:
  assumes "coefficient_hom h"
  shows "\<exists>!F. coefficient_hom F \<and> (\<forall>c. F (biv_monom c 0 0) = h c) \<and>
    F (biv_monom 1 1 0) = x \<and> F (biv_monom 1 0 1) = y"
proof (rule ex1I[of _ "biv_eval h x y"])
  show "coefficient_hom (biv_eval h x y) \<and>
    (\<forall>c. biv_eval h x y (biv_monom c 0 0) = h c) \<and>
    biv_eval h x y (biv_monom 1 1 0) = x \<and> biv_eval h x y (biv_monom 1 0 1) = y"
    using biv_eval_hom[OF assms] assms
    by (simp only: biv_eval_monom[OF assms]; simp add: coefficient_hom_def)
next
  fix F
  assume F: "coefficient_hom F \<and> (\<forall>c. F (biv_monom c 0 0) = h c) \<and>
    F (biv_monom 1 1 0) = x \<and> F (biv_monom 1 0 1) = y"
  show "F = biv_eval h x y"
    by (rule biv_hom_uniqueness[OF assms]) (use F in auto)
qed

section \<open>PBW Symbol\<close>

definition pbw_pair_support :: "'a::field poly_operator \<Rightarrow> (nat \<times> nat) set" where
  "pbw_pair_support T = {u. pbw_coeff T (fst u) (snd u) \<noteq> 0}"
definition pbw_symbol :: "'a::field poly_operator \<Rightarrow> 'a bivariate" where
  "pbw_symbol T = (if finite (pbw_pair_support T) then
    (\<Sum>u\<in>pbw_pair_support T. biv_monom (pbw_coeff T (fst u) (snd u)) (fst u) (snd u)) else 0)"
definition pair_grade :: "nat \<times> nat \<Rightarrow> int" where
  "pair_grade u = int (fst u) - int (snd u)"
definition exponent_grade :: "(bool \<Rightarrow> nat) \<Rightarrow> int" where
  "exponent_grade e = int (e False) - int (e True)"
lemma exponent_grade_pair [simp]: "exponent_grade (pair_exponent u) = pair_grade u"
  by (simp add: exponent_grade_def pair_exponent_def pair_grade_def)
definition weyl_mass :: "'a::field poly_operator \<Rightarrow> nat" where
  "weyl_mass T = card (pair_grade ` biv_support (pbw_symbol T))"

lemma weyl_mass_exponent_form:
  "weyl_mass T = card (exponent_grade ` (pair_exponent ` biv_support (pbw_symbol T)))"
  by (simp add: weyl_mass_def image_image comp_def)

lemma pbw_symbol_infinite_support:
  "\<not> finite (pbw_pair_support T) \<Longrightarrow> pbw_symbol T = 0"
  by (simp add: pbw_symbol_def)
lemma pbw_symbol_coeff_finite:
  "finite (pbw_pair_support T) \<Longrightarrow> biv_coeff (pbw_symbol T) i j = pbw_coeff T i j"
  by (simp add: pbw_symbol_def biv_sum_monom_coeff pbw_pair_support_def)
lemma pbw_symbol_support_finite:
  "finite (pbw_pair_support T) \<Longrightarrow> biv_support (pbw_symbol T) = pbw_pair_support T"
  by (auto simp: biv_support_def pbw_symbol_coeff_finite pbw_pair_support_def)
lemma weyl_finite_pbw_pair_support:
  "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set) \<Longrightarrow> finite (pbw_pair_support T)"
  unfolding pbw_pair_support_def by (rule weyl_pbw_finite_support)
lemma weyl_symbol_coeff:
  "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set) \<Longrightarrow>
    biv_coeff (pbw_symbol T) i j = pbw_coeff T i j"
  by (intro pbw_symbol_coeff_finite weyl_finite_pbw_pair_support)
lemma weyl_symbol_support:
  "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set) \<Longrightarrow>
    biv_support (pbw_symbol T) = pbw_pair_support T"
  by (intro pbw_symbol_support_finite weyl_finite_pbw_pair_support)
lemma weyl_mass_grade_support:
  "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set) \<Longrightarrow>
    weyl_mass T = card ((\<lambda>u. int (fst u) - int (snd u)) ` pbw_pair_support T)"
  by (simp add: weyl_mass_def weyl_symbol_support pair_grade_def)
lemma weyl_symbol_injective:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
    "pbw_symbol T = pbw_symbol U"
  shows "T = U"
proof (rule weyl_pbw_injective[OF assms(1,2)])
  fix i j
  show "pbw_coeff T i j = pbw_coeff U i j"
    using weyl_symbol_coeff[OF assms(1), of i j] weyl_symbol_coeff[OF assms(2), of i j] assms(3)
      by simp
qed
lemma pbw_symbol_zero [simp]: "pbw_symbol 0 = 0"
  by (simp add: pbw_symbol_def pbw_pair_support_def pbw_coeff_def coeff_poly_def)
lemma weyl_mass_zero [simp]: "weyl_mass 0 = 0"
  by (simp add: weyl_mass_def)
lemma pbw_symbol_normal_monomial:
  "pbw_symbol (normal_monomial a b :: 'a::field_char_0 poly_operator) = biv_monom 1 a b"
proof -
  have supp: "pbw_pair_support (normal_monomial a b :: 'a poly_operator) = {(a,b)}"
    by (auto simp: pbw_pair_support_def pbw_coeff_normal_monomial prod_eq_iff)
  show ?thesis by (simp add: pbw_symbol_def supp pbw_coeff_normal_monomial)
qed
lemma weyl_mass_normal_monomial:
  "weyl_mass (normal_monomial a b :: 'a::field_char_0 poly_operator) = 1"
proof -
  have supp: "biv_support (biv_monom (1::'a) a b) = {(a,b)}"
    by (auto simp: biv_support_def prod_eq_iff)
  show ?thesis by (simp add: weyl_mass_def pbw_symbol_normal_monomial supp)
qed

lemma pbw_symbol_finite_normal_sum:
  assumes "finite S"
  shows "pbw_symbol (finite_normal_sum S c :: 'a::field_char_0 poly_operator) =
    (\<Sum>u\<in>S. biv_monom (c u) (fst u) (snd u))"
  by (rule biv_eqI)
     (simp only: weyl_symbol_coeff[OF finite_normal_sum_in_weyl[OF assms]]
       pbw_coeff_finite_normal_sum[OF assms] biv_sum_monom_coeff[OF assms])
lemma symbol_finite_normal_expansion:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> finite_normal_sum {u. c u \<noteq> 0} c = T \<and>
    pbw_symbol T = (\<Sum>u\<in>{u. c u \<noteq> 0}. biv_monom (c u) (fst u) (snd u))"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF assms] by blast
  show ?thesis
    by (rule exI[of _ c]) (use fin rep pbw_symbol_finite_normal_sum[OF fin, of c] in auto)
qed
lemma mass_finite_normal_expansion:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> finite_normal_sum {u. c u \<noteq> 0} c = T \<and>
    weyl_mass T = card (pair_grade ` {u. c u \<noteq> 0})"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF assms] by blast
  have supp: "biv_support (pbw_symbol T) = {u. c u \<noteq> 0}"
    using pbw_symbol_finite_normal_sum[OF fin, of c] rep
    by (simp add: biv_support_sum_monom[OF fin])
  show ?thesis by (rule exI[of _ c]) (use fin rep supp in \<open>simp add: weyl_mass_def\<close>)
qed

lemma pbw_coeff_diff:
  "pbw_coeff (T-U) i j = pbw_coeff T i j - pbw_coeff U i j"
  by (simp add: pbw_coeff_def coeff_poly_def smult_diff_right algebra_simps sum_subtractf)
lemma weyl_symbol_add:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
  shows "pbw_symbol (T+U) = pbw_symbol T + pbw_symbol U"
proof -
  have mem: "T+U \<in> weyl_algebra" using assms unfolding weyl_algebra_def by (rule op_adjoin.add)
  show ?thesis by (rule biv_eqI)
    (simp only: weyl_symbol_coeff[OF mem] biv_coeff_add weyl_symbol_coeff[OF assms(1)]
      weyl_symbol_coeff[OF assms(2)] pbw_coeff_add)
qed
lemma weyl_symbol_smult:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "pbw_symbol (\<lambda>p. smult c (T p)) = smult [:c:] (pbw_symbol T)"
proof -
  have mem: "(\<lambda>p. smult c (T p)) \<in> weyl_algebra"
    using assms unfolding weyl_algebra_def by (rule op_adjoin_smult)
  show ?thesis by (rule biv_eqI)
    (simp only: weyl_symbol_coeff[OF mem] biv_coeff_smult weyl_symbol_coeff[OF assms]
        pbw_coeff_smult)
qed
lemma weyl_symbol_sub:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
  shows "pbw_symbol (T-U) = pbw_symbol T - pbw_symbol U"
proof -
  have mem: "T-U \<in> weyl_algebra" using assms unfolding weyl_algebra_def by (rule op_adjoin.diff)
  show ?thesis by (rule biv_eqI)
    (simp only: weyl_symbol_coeff[OF mem] biv_coeff_diff weyl_symbol_coeff[OF assms(1)]
      weyl_symbol_coeff[OF assms(2)] pbw_coeff_diff)
qed
lemma sum_neg_one_pow_choose:
  "(\<Sum>k\<in>{..<Suc j}. (-1) ^ (j-k) * of_nat (j choose k)) =
    (if j = 0 then 1 else 0 :: 'a::field)"
  using alternating_binomial_falling[of j 0, where 'a='a]
  by (simp add: falling_coeff_def)
lemma coeff_poly_zero_derivative_monomial:
  "coeff_poly (normal_monomial a 0 :: 'a::field poly_operator) j =
    (if j = 0 then [:0, 1:] ^ a else 0)"
proof -
  have terms: "(\<Sum>k\<in>{..<Suc j}. smult ((-1) ^ (j-k) * of_nat (j choose k))
      ([:0, 1:] ^ (j-k) * normal_monomial a 0 ([:0, 1:] ^ k))) =
    smult (\<Sum>k\<in>{..<Suc j}. (-1) ^ (j-k) * of_nat (j choose k) * falling_coeff k 0)
      ([:0, 1:] ^ (a+j))"
    unfolding smult_sum
  proof (rule sum.cong[OF refl])
    fix k assume "k \<in> {..<Suc j}"
    then have kle: "k \<le> j" by simp
    show "smult ((-1) ^ (j-k) * of_nat (j choose k))
      ([:0, 1:] ^ (j-k) * normal_monomial a 0 ([:0, 1:] ^ k)) =
      smult ((-1) ^ (j-k) * of_nat (j choose k) * falling_coeff k 0) ([:0, 1:] ^ (a+j))"
      using normal_coefficient_term[OF kle, of a 0] by simp
  qed
  show ?thesis unfolding coeff_poly_def terms alternating_binomial_falling
    by (cases "j = 0") (simp_all add: smult_smult)
qed
lemma coeff_poly_x_op:
  "coeff_poly (x_op :: 'a::field poly_operator) j = (if j = 0 then [:0, 1:] else 0)"
  using coeff_poly_zero_derivative_monomial[of 1 j, where 'a='a]
  by (simp add: normal_monomial_def)
lemma pbw_coeff_x_op:
  "pbw_coeff (x_op :: 'a::field poly_operator) i j = (if i = 1 \<and> j = 0 then 1 else 0)"
  by (auto simp: pbw_coeff_def coeff_poly_x_op coeff_pCons split: nat.split)
lemma symbol_x_op:
  "pbw_symbol (x_op :: 'a::field poly_operator) = biv_monom 1 1 0"
proof -
  have supp: "pbw_pair_support (x_op :: 'a poly_operator) = {(1,0)}"
    by (auto simp: pbw_pair_support_def pbw_coeff_x_op prod_eq_iff)
  show ?thesis by (simp add: pbw_symbol_def supp pbw_coeff_x_op)
qed
lemma mass_x_op: "weyl_mass (x_op :: 'a::field poly_operator) = 1"
proof -
  have supp: "biv_support (biv_monom (1::'a) 1 0) = {(1,0)}"
    by (auto simp: biv_support_def prod_eq_iff)
  show ?thesis by (simp only: weyl_mass_def symbol_x_op supp; simp)
qed

lemma symbol_support_finite_expansion:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> finite_normal_sum {u. c u \<noteq> 0} c = T \<and>
    biv_support (pbw_symbol T) = {u. c u \<noteq> 0}"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    and sym: "pbw_symbol T = (\<Sum>u\<in>{u. c u \<noteq> 0}. biv_monom (c u) (fst u) (snd u))"
    using symbol_finite_normal_expansion[OF assms] by blast
  show ?thesis by (rule exI[of _ c])
    (simp add: fin rep sym biv_support_sum_monom[OF fin])
qed

lemma symbol_support_finite_sum:
  assumes "finite S"
  shows "biv_support (pbw_symbol (finite_normal_sum S c :: 'a::field_char_0 poly_operator)) =
    {u\<in>S. c u \<noteq> 0}"
  by (simp only: pbw_symbol_finite_normal_sum[OF assms] biv_support_sum_monom[OF assms])
lemma mass_finite_sum_grade:
  assumes "finite S"
  shows "weyl_mass (finite_normal_sum S c :: 'a::field_char_0 poly_operator) =
    card (pair_grade ` {u\<in>S. c u \<noteq> 0})"
  by (simp only: weyl_mass_def symbol_support_finite_sum[OF assms])

section \<open>Weighted Components\<close>

definition coordinate_weight :: "int \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> int" where
  "coordinate_weight rho sigma b = (if b then sigma else rho)"
lemma coordinate_weight_eta:
  "coordinate_weight (w False) (w True) = w"
  by (rule ext) (simp add: coordinate_weight_def split: bool.split)
definition pair_weight :: "int \<Rightarrow> int \<Rightarrow> nat \<times> nat \<Rightarrow> int" where
  "pair_weight rho sigma u = int (fst u) * rho + int (snd u) * sigma"
definition weighted_component :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a::field bivariate \<Rightarrow> 'a bivariate" where
  "weighted_component rho sigma m p =
    (let q = Power_Products.except (biv_sparse p) {u. pair_weight rho sigma u \<noteq> m}
     in \<Sum>u\<in>Poly_Mapping.keys q. biv_monom (Poly_Mapping.lookup q u) (fst u) (snd u))"
definition weighted_degree :: "int \<Rightarrow> int \<Rightarrow> 'a::field bivariate \<Rightarrow> int bot" where
  "weighted_degree rho sigma p = (if biv_support p = {} then bot.Bot
    else bot.Value (Max (pair_weight rho sigma ` biv_support p)))"
definition v_degree :: "int \<Rightarrow> int \<Rightarrow> 'a::field poly_operator \<Rightarrow> int" where
  "v_degree rho sigma T = (case weighted_degree rho sigma (pbw_symbol T) of bot.Bot \<Rightarrow> 0 | bot.Value d \<Rightarrow> d)"
definition leading_form :: "int \<Rightarrow> int \<Rightarrow> 'a::field poly_operator \<Rightarrow> 'a bivariate" where
  "leading_form rho sigma T = weighted_component rho sigma (v_degree rho sigma T) (pbw_symbol T)"

lemma weighted_component_coeff:
  "biv_coeff (weighted_component rho sigma m p) i j =
    (if pair_weight rho sigma (i,j) = m then biv_coeff p i j else 0)"
proof -
  let ?q = "Power_Products.except (biv_sparse p) {u. pair_weight rho sigma u \<noteq> m}"
  have "biv_coeff (weighted_component rho sigma m p) i j =
    (if (i,j) \<in> Poly_Mapping.keys ?q then Poly_Mapping.lookup ?q (i,j) else 0)"
    unfolding weighted_component_def Let_def
    by (rule biv_sum_monom_coeff) (rule Poly_Mapping.finite_keys)
  also have "\<dots> = Poly_Mapping.lookup ?q (i,j)"
    by (simp add: Poly_Mapping.in_keys_iff)
  also have "\<dots> = (if pair_weight rho sigma (i,j) = m then biv_coeff p i j else 0)"
    by (simp add: Power_Products.lookup_except lookup_biv_sparse)
  finally show ?thesis .
qed
lemma weighted_component_zero [simp]: "weighted_component rho sigma m 0 = 0"
  by (rule biv_eqI) (simp add: weighted_component_coeff)
lemma weighted_component_add:
  "weighted_component rho sigma m (p+q) = weighted_component rho sigma m p + weighted_component rho sigma m q"
  by (rule biv_eqI) (simp add: weighted_component_coeff)
lemma weighted_component_smult:
  "weighted_component rho sigma m (smult [:c:] p) = smult [:c:] (weighted_component rho sigma m p)"
  by (rule biv_eqI) (simp add: weighted_component_coeff)
lemma weighted_component_support:
  "biv_support (weighted_component rho sigma m p) = {u\<in>biv_support p. pair_weight rho sigma u = m}"
  by (auto simp: biv_support_def weighted_component_coeff)
lemma biv_support_empty_iff [simp]: "biv_support p = {} \<longleftrightarrow> p = 0"
proof
  assume "biv_support p = {}"
  then have "\<And>i j. biv_coeff p i j = 0" by (auto simp: biv_support_def)
  then show "p=0" by (rule_tac biv_eqI) simp
qed simp
lemma weighted_degree_zero [simp]: "weighted_degree rho sigma 0 = bot.Bot"
  by (simp add: weighted_degree_def)
lemma weighted_degree_bot_iff [simp]: "weighted_degree rho sigma p = bot.Bot \<longleftrightarrow> p = 0"
  by (simp add: weighted_degree_def)
lemma weighted_degree_support_bound:
  assumes "weighted_degree rho sigma p = bot.Value m" "u \<in> biv_support p"
  shows "pair_weight rho sigma u \<le> m"
proof -
  have ne: "biv_support p \<noteq> {}" using assms(2) by blast
  have val: "m = Max (pair_weight rho sigma ` biv_support p)"
    using assms(1) ne by (simp add: weighted_degree_def)
  show ?thesis unfolding val by (rule Max_ge) (use assms(2) in auto)
qed
lemma weighted_degree_attained:
  assumes "weighted_degree rho sigma p = bot.Value m"
  shows "\<exists>u\<in>biv_support p. pair_weight rho sigma u = m"
proof -
  have ne: "biv_support p \<noteq> {}" using assms by (auto simp: weighted_degree_def split: if_splits)
  have val: "m = Max (pair_weight rho sigma ` biv_support p)"
    using assms ne by (simp add: weighted_degree_def)
  have "Max (pair_weight rho sigma ` biv_support p) \<in> pair_weight rho sigma ` biv_support p"
    by (rule Max_in) (use ne in auto)
  then show ?thesis unfolding val by auto
qed
lemma weighted_top_component_nonzero:
  "weighted_degree rho sigma p = bot.Value m \<Longrightarrow> weighted_component rho sigma m p \<noteq> 0"
proof -
  assume deg: "weighted_degree rho sigma p = bot.Value m"
  obtain u where mem: "u \<in> biv_support p" and wt: "pair_weight rho sigma u = m"
    using weighted_degree_attained[OF deg] by blast
  have "biv_coeff (weighted_component rho sigma m p) (fst u) (snd u) \<noteq> 0"
    using mem wt by (simp add: weighted_component_coeff biv_support_def)
  then show ?thesis by auto
qed

lemma expo_weight:
  "(\<Sum>b\<in>UNIV. int (pair_exponent (i,j) b) * coordinate_weight rho sigma b) =
    int i * rho + int j * sigma"
  by (simp add: UNIV_bool pair_exponent_def coordinate_weight_def add.commute)
lemma normal_contraction_weight:
  assumes "k \<le> min c b"
  shows "pair_weight rho sigma (a+c-k,b+d-k) + int k * (rho+sigma) =
    pair_weight rho sigma (a+c,b+d)"
proof -
  have ac: "k \<le> a+c" and bd: "k \<le> b+d" using assms by auto
  show ?thesis by (simp add: pair_weight_def of_nat_diff ac bd algebra_simps)
qed
lemma normal_contraction_weight_lt:
  assumes "0 < rho+sigma" "k \<le> min c b" "0 < k"
  shows "pair_weight rho sigma (a+c-k,b+d-k) < pair_weight rho sigma (a+c,b+d)"
proof -
  have drop: "0 < int k * (rho+sigma)" using assms by (intro mult_pos_pos) auto
  show ?thesis using normal_contraction_weight[OF assms(2), of rho sigma a d] drop by arith
qed

lemma weighted_support_monom:
  "c \<noteq> 0 \<Longrightarrow> biv_support (biv_monom c a b) = {(a,b)}"
  by (auto simp: biv_support_def prod_eq_iff)
lemma weighted_degree_monom:
  "c \<noteq> 0 \<Longrightarrow> weighted_degree rho sigma (biv_monom c a b) =
    bot.Value (pair_weight rho sigma (a,b))"
  by (simp add: weighted_degree_def weighted_support_monom)
lemma weighted_component_monom:
  "weighted_component rho sigma m (biv_monom c a b) =
    (if pair_weight rho sigma (a,b) = m then biv_monom c a b else 0)"
  by (rule biv_eqI) (auto simp: weighted_component_coeff)
lemma v_degree_normal_monomial:
  "v_degree rho sigma (normal_monomial a b :: 'a::field_char_0 poly_operator) =
    pair_weight rho sigma (a,b)"
  by (simp add: v_degree_def pbw_symbol_normal_monomial weighted_degree_monom)
lemma leading_normal_monomial:
  "leading_form rho sigma (normal_monomial a b :: 'a::field_char_0 poly_operator) = biv_monom 1 a b"
  by (simp add: leading_form_def pbw_symbol_normal_monomial v_degree_normal_monomial
      weighted_component_monom)

section \<open>Partial Derivatives\<close>

definition biv_dx :: "'a::field bivariate \<Rightarrow> 'a bivariate" where
  "biv_dx p = map_poly pderiv p"
definition biv_dy :: "'a::field bivariate \<Rightarrow> 'a bivariate" where
  "biv_dy p = pderiv p"
definition biv_deriv :: "bool \<Rightarrow> 'a::field bivariate \<Rightarrow> 'a bivariate" where
  "biv_deriv is_y p = (if is_y then biv_dy p else biv_dx p)"
definition biv_poisson :: "'a::field bivariate \<Rightarrow> 'a bivariate \<Rightarrow> 'a bivariate" where
  "biv_poisson p q = biv_dy p * biv_dx q - biv_dx p * biv_dy q"
lemma biv_dx_coeff:
  "biv_coeff (biv_dx p) i j = of_nat (Suc i) * biv_coeff p (Suc i) j"
  by (simp add: biv_coeff_def biv_dx_def coeff_map_poly coeff_pderiv)
lemma biv_dy_coeff:
  "biv_coeff (biv_dy p) i j = of_nat (Suc j) * biv_coeff p i (Suc j)"
  by (simp add: biv_coeff_def biv_dy_def coeff_pderiv of_nat_poly)
lemma biv_dx_zero [simp]: "biv_dx 0 = 0"
  by (simp add: biv_dx_def)
lemma biv_dy_zero [simp]: "biv_dy 0 = 0"
  by (simp add: biv_dy_def)
lemma pair_weight_Suc_x:
  "pair_weight rho sigma (Suc i,j) = pair_weight rho sigma (i,j) + rho"
  by (simp add: pair_weight_def algebra_simps)
lemma pair_weight_Suc_y:
  "pair_weight rho sigma (i,Suc j) = pair_weight rho sigma (i,j) + sigma"
  by (simp add: pair_weight_def algebra_simps)
lemma biv_dx_component:
  "biv_dx (weighted_component rho sigma m p) = weighted_component rho sigma (m-rho) (biv_dx p)"
  by (rule biv_eqI)
     (auto simp: biv_dx_coeff weighted_component_coeff pair_weight_Suc_x)
lemma biv_dy_component:
  "biv_dy (weighted_component rho sigma m p) = weighted_component rho sigma (m-sigma) (biv_dy p)"
  by (rule biv_eqI)
     (auto simp: biv_dy_coeff weighted_component_coeff pair_weight_Suc_y)
lemma biv_deriv_component:
  "biv_deriv is_y (weighted_component rho sigma m p) =
    weighted_component rho sigma (m - (if is_y then sigma else rho)) (biv_deriv is_y p)"
  by (cases is_y) (simp_all add: biv_deriv_def biv_dx_component biv_dy_component)
lemma biv_dx_support_weight:
  assumes "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    "u \<in> biv_support (biv_dx p)"
  shows "pair_weight rho sigma u \<le> m-rho"
proof -
  have coeff: "biv_coeff p (Suc (fst u)) (snd u) \<noteq> 0"
    using assms(2) by (auto simp: biv_support_def biv_dx_coeff)
  have mem: "(Suc (fst u), snd u) \<in> biv_support p" using coeff by (simp add: biv_support_def)
  have "pair_weight rho sigma u + rho \<le> m"
    using assms(1)[OF mem] by (simp add: pair_weight_Suc_x)
  then show ?thesis by arith
qed
lemma biv_dy_support_weight:
  assumes "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    "u \<in> biv_support (biv_dy p)"
  shows "pair_weight rho sigma u \<le> m-sigma"
proof -
  have coeff: "biv_coeff p (fst u) (Suc (snd u)) \<noteq> 0"
    using assms(2) by (auto simp: biv_support_def biv_dy_coeff)
  have mem: "(fst u, Suc (snd u)) \<in> biv_support p" using coeff by (simp add: biv_support_def)
  have "pair_weight rho sigma u + sigma \<le> m"
    using assms(1)[OF mem] by (simp add: pair_weight_Suc_y)
  then show ?thesis by arith
qed
lemma biv_deriv_support_weight:
  assumes "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    "u \<in> biv_support (biv_deriv is_y p)"
  shows "pair_weight rho sigma u \<le> m - (if is_y then sigma else rho)"
proof (cases is_y)
  case True
  have mem: "u \<in> biv_support (biv_dy p)" using assms(2) True by (simp add: biv_deriv_def)
  show ?thesis using biv_dy_support_weight[OF assms(1) mem] True by simp
next
  case False
  have mem: "u \<in> biv_support (biv_dx p)" using assms(2) False by (simp add: biv_deriv_def)
  show ?thesis using biv_dx_support_weight[OF assms(1) mem] False by simp
qed

lemma biv_dx_monom:
  "biv_dx (biv_monom c a b) = biv_monom (of_nat a * c) (a-1) b"
  by (simp add: biv_dx_def biv_monom_def map_poly_monom pderiv_monom)
lemma biv_dy_monom:
  "biv_dy (biv_monom c a b) = biv_monom (of_nat b * c) a (b-1)"
  by (simp add: biv_dy_def biv_monom_def pderiv_monom of_nat_poly smult_monom)

section \<open>Weighted Newton Definitions\<close>

definition is_direction :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "is_direction rho sigma \<longleftrightarrow> gcd (nat (abs rho)) (nat (abs sigma)) = 1 \<and> 0 < rho+sigma"
definition in_direction :: "int \<Rightarrow> int \<Rightarrow> 'a::field poly_operator \<Rightarrow> bool" where
  "in_direction rho sigma T \<longleftrightarrow> 1 < card (biv_support (leading_form rho sigma T))"
definition strict_crossing :: "int \<Rightarrow> int \<Rightarrow> 'a::field poly_operator \<Rightarrow> bool" where
  "strict_crossing rho sigma T \<longleftrightarrow> in_direction rho sigma T \<and>
    (\<exists>u\<in>biv_support (leading_form rho sigma T). 0 < pair_grade u) \<and>
    (\<exists>u\<in>biv_support (leading_form rho sigma T). pair_grade u < 0)"
definition total_degree :: "'a::field poly_operator \<Rightarrow> nat" where
  "total_degree T = Max (insert 0 ((\<lambda>u. fst u + snd u) ` biv_support (pbw_symbol T)))"
definition cut_poly :: "int \<Rightarrow> int \<Rightarrow> 'a::field poly_operator \<Rightarrow> 'a poly" where
  "cut_poly rho sigma T = map_poly (\<lambda>p. poly p 1) (leading_form rho sigma T)"
lemma cut_poly_coeff:
  "coeff (cut_poly rho sigma T) j = poly (coeff (leading_form rho sigma T) j) 1"
  by (simp add: cut_poly_def coeff_map_poly)
lemma v_degree_zero [simp]: "v_degree rho sigma 0 = 0"
  by (simp add: v_degree_def)
lemma leading_form_zero [simp]: "leading_form rho sigma 0 = 0"
  by (simp add: leading_form_def)
lemma total_degree_zero [simp]: "total_degree 0 = 0"
  by (simp add: total_degree_def)
lemma cut_poly_zero [simp]: "cut_poly rho sigma 0 = 0"
  by (simp add: cut_poly_def)

lemma constant_polynomial_hom:
  "coefficient_hom (\<lambda>c::'a::field. [:c:] :: 'a poly)"
  by (simp add: coefficient_hom_def one_pCons)
lemma cut_poly_universal_eval:
  "cut_poly rho sigma T = biv_eval (\<lambda>c. [:c:]) 1 [:0,1:] (leading_form rho sigma T)"
proof -
  have eval: "map_poly (\<lambda>q::'a::field poly. poly q 1) = biv_eval (\<lambda>c. [:c:]) 1 [:0,1:]"
    by (rule biv_hom_uniqueness)
       (simp_all add: constant_polynomial_hom coefficient_hom_map_poly coefficient_hom_poly_eval
         biv_monom_def map_poly_monom poly_monom monom_altdef map_poly_pCons)
  show ?thesis by (simp only: cut_poly_def eval)
qed

lemma exponent_total_pair:
  "(\<Sum>b\<in>UNIV. pair_exponent (i,j) b) = i+j"
  by (simp add: UNIV_bool pair_exponent_def add.commute)
lemma total_degree_normal_monomial:
  "total_degree (normal_monomial a b :: 'a::field_char_0 poly_operator) = a+b"
  by (simp add: total_degree_def pbw_symbol_normal_monomial weighted_support_monom)

section \<open>Weighted Product Components\<close>

lemma biv_coeff_product:
  "biv_coeff (p*q) i j = (\<Sum>b\<le>j. \<Sum>a\<le>i. biv_coeff p a b * biv_coeff q (i-a) (j-b))"
  by (simp add: biv_coeff_def coeff_mult coeff_sum)
lemma pair_weight_split:
  "a \<le> i \<Longrightarrow> b \<le> j \<Longrightarrow>
    pair_weight rho sigma (a,b) + pair_weight rho sigma (i-a,j-b) = pair_weight rho sigma (i,j)"
  by (simp add: pair_weight_def of_nat_diff algebra_simps)
lemma weighted_product_term:
  fixes x y :: "'a::field" and u v w m n :: int
  assumes sum: "u+v=w" and xb: "x \<noteq> 0 \<Longrightarrow> u \<le> m" and yb: "y \<noteq> 0 \<Longrightarrow> v \<le> n"
  shows "(if w=m+n then x*y else 0) = (if u=m then x else 0) * (if v=n then y else 0)"
proof (cases "x=0 \<or> y=0")
  case True then show ?thesis by auto
next
  case False
  have bounds: "u \<le> m" "v \<le> n" using xb yb False by auto
  have eq: "w=m+n \<longleftrightarrow> u=m \<and> v=n" using sum bounds by linarith
  show ?thesis by (simp only: eq) auto
qed
lemma weighted_component_product_of_bounds:
  assumes p: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and q: "\<And>u. u \<in> biv_support q \<Longrightarrow> pair_weight rho sigma u \<le> n"
  shows "weighted_component rho sigma (m+n) (p*q) =
    weighted_component rho sigma m p * weighted_component rho sigma n q"
proof (rule biv_eqI)
  fix i j
  have point: "(if pair_weight rho sigma (i,j)=m+n then
      biv_coeff p a b * biv_coeff q (i-a) (j-b) else 0) =
    (if pair_weight rho sigma (a,b)=m then biv_coeff p a b else 0) *
    (if pair_weight rho sigma (i-a,j-b)=n then biv_coeff q (i-a) (j-b) else 0)"
    if "a \<le> i" "b \<le> j" for a b
  proof (rule weighted_product_term[OF pair_weight_split[OF that]])
    assume "biv_coeff p a b \<noteq> 0"
    then have "(a,b) \<in> biv_support p" by (simp add: biv_support_def)
    then show "pair_weight rho sigma (a,b) \<le> m" by (rule p)
  next
    assume "biv_coeff q (i-a) (j-b) \<noteq> 0"
    then have "(i-a,j-b) \<in> biv_support q" by (simp add: biv_support_def)
    then show "pair_weight rho sigma (i-a,j-b) \<le> n" by (rule q)
  qed
  have lhs: "biv_coeff (weighted_component rho sigma (m+n) (p*q)) i j =
    (\<Sum>b\<le>j. \<Sum>a\<le>i. if pair_weight rho sigma (i,j)=m+n then
      biv_coeff p a b * biv_coeff q (i-a) (j-b) else 0)"
    by (simp only: weighted_component_coeff biv_coeff_product;
        cases "pair_weight rho sigma (i,j)=m+n"; simp)
  show "biv_coeff (weighted_component rho sigma (m+n) (p*q)) i j =
    biv_coeff (weighted_component rho sigma m p * weighted_component rho sigma n q) i j"
    unfolding lhs biv_coeff_product
  proof (rule sum.cong[OF refl])
    fix b assume b: "b \<in> {..j}"
    show "(\<Sum>a\<le>i. if pair_weight rho sigma (i,j)=m+n then
      biv_coeff p a b * biv_coeff q (i-a) (j-b) else 0) =
      (\<Sum>a\<le>i. biv_coeff (weighted_component rho sigma m p) a b *
        biv_coeff (weighted_component rho sigma n q) (i-a) (j-b))"
    proof (rule sum.cong[OF refl])
      fix a assume a: "a \<in> {..i}"
      show "(if pair_weight rho sigma (i,j)=m+n then
        biv_coeff p a b * biv_coeff q (i-a) (j-b) else 0) =
        biv_coeff (weighted_component rho sigma m p) a b *
        biv_coeff (weighted_component rho sigma n q) (i-a) (j-b)"
        using point[of a b] a b by (simp add: weighted_component_coeff)
    qed
  qed
qed
lemma weighted_component_product_at_top:
  assumes "weighted_degree rho sigma p = bot.Value m" "weighted_degree rho sigma q = bot.Value n"
  shows "weighted_component rho sigma (m+n) (p*q) =
    weighted_component rho sigma m p * weighted_component rho sigma n q"
  by (rule weighted_component_product_of_bounds)
     (auto intro: weighted_degree_support_bound[OF assms(1)]
         weighted_degree_support_bound[OF assms(2)])
lemma weighted_component_diff:
  "weighted_component rho sigma m (p-q) = weighted_component rho sigma m p - weighted_component rho sigma m q"
  by (rule biv_eqI) (simp add: weighted_component_coeff)
lemma poisson_weighted_component_of_bounds:
  assumes p: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and q: "\<And>u. u \<in> biv_support q \<Longrightarrow> pair_weight rho sigma u \<le> n"
  shows "weighted_component rho sigma (m+n-(rho+sigma)) (biv_poisson p q) =
    biv_poisson (weighted_component rho sigma m p) (weighted_component rho sigma n q)"
proof -
  have py: "\<And>u. u \<in> biv_support (biv_dy p) \<Longrightarrow> pair_weight rho sigma u \<le> m-sigma"
    by (rule biv_dy_support_weight[OF p])
  have px: "\<And>u. u \<in> biv_support (biv_dx p) \<Longrightarrow> pair_weight rho sigma u \<le> m-rho"
    by (rule biv_dx_support_weight[OF p])
  have qy: "\<And>u. u \<in> biv_support (biv_dy q) \<Longrightarrow> pair_weight rho sigma u \<le> n-sigma"
    by (rule biv_dy_support_weight[OF q])
  have qx: "\<And>u. u \<in> biv_support (biv_dx q) \<Longrightarrow> pair_weight rho sigma u \<le> n-rho"
    by (rule biv_dx_support_weight[OF q])
  have w1: "m+n-(rho+sigma) = (m-sigma)+(n-rho)" by arith
  have w2: "m+n-(rho+sigma) = (m-rho)+(n-sigma)" by arith
  have first: "weighted_component rho sigma (m+n-(rho+sigma)) (biv_dy p * biv_dx q) =
    weighted_component rho sigma (m-sigma) (biv_dy p) * weighted_component rho sigma (n-rho) (biv_dx q)"
    unfolding w1 by (rule weighted_component_product_of_bounds[OF py qx])
  have second: "weighted_component rho sigma (m+n-(rho+sigma)) (biv_dx p * biv_dy q) =
    weighted_component rho sigma (m-rho) (biv_dx p) * weighted_component rho sigma (n-sigma) (biv_dy q)"
    unfolding w2 by (rule weighted_component_product_of_bounds[OF px qy])
  show ?thesis
    by (simp only: biv_poisson_def weighted_component_diff first second biv_dx_component
        biv_dy_component)
qed

section \<open>Weighted Degree Bounds\<close>

lemma biv_support_add_subset:
  "biv_support (p+q) \<subseteq> biv_support p \<union> biv_support q"
  by (auto simp: biv_support_def)

lemma biv_support_diff_subset:
  "biv_support (p-q) \<subseteq> biv_support p \<union> biv_support q"
  by (auto simp: biv_support_def)

lemma biv_support_sum_subset:
  assumes "finite S"
  shows "biv_support (\<Sum>i\<in>S. f i) \<subseteq> (\<Union>i\<in>S. biv_support (f i))"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert i S)
  have sub: "biv_support (f i + (\<Sum>j\<in>S. f j)) \<subseteq>
    biv_support (f i) \<union> biv_support (\<Sum>j\<in>S. f j)"
    by (rule biv_support_add_subset)
  show ?case using sub insert.IH insert.hyps by auto
qed

lemma biv_support_weight_add:
  assumes p: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and q: "\<And>u. u \<in> biv_support q \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and u: "u \<in> biv_support (p+q)"
  shows "pair_weight rho sigma u \<le> m"
  using biv_support_add_subset u p q by blast

lemma biv_support_weight_diff:
  assumes p: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and q: "\<And>u. u \<in> biv_support q \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and u: "u \<in> biv_support (p-q)"
  shows "pair_weight rho sigma u \<le> m"
  using biv_support_diff_subset u p q by blast

lemma biv_support_weight_sum:
  assumes fin: "finite S"
    and bound: "\<And>i u. i \<in> S \<Longrightarrow> u \<in> biv_support (f i) \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and u: "u \<in> biv_support (\<Sum>i\<in>S. f i)"
  shows "pair_weight rho sigma u \<le> m"
  using biv_support_sum_subset[OF fin] u bound by blast

lemma biv_support_weight_product:
  assumes p: "\<And>v. v \<in> biv_support p \<Longrightarrow> pair_weight rho sigma v \<le> m"
    and q: "\<And>v. v \<in> biv_support q \<Longrightarrow> pair_weight rho sigma v \<le> n"
    and u: "u \<in> biv_support (p*q)"
  shows "pair_weight rho sigma u \<le> m+n"
proof -
  have nz: "(\<Sum>b\<le>snd u. \<Sum>a\<le>fst u.
    biv_coeff p a b * biv_coeff q (fst u-a) (snd u-b)) \<noteq> 0"
    using u by (simp add: biv_support_def biv_coeff_product)
  obtain b where b: "b \<in> {..snd u}"
    and bnz: "(\<Sum>a\<le>fst u. biv_coeff p a b * biv_coeff q (fst u-a) (snd u-b)) \<noteq> 0"
    by (rule sum.not_neutral_contains_not_neutral[OF nz])
  obtain a where a: "a \<in> {..fst u}"
    and anz: "biv_coeff p a b * biv_coeff q (fst u-a) (snd u-b) \<noteq> 0"
    by (rule sum.not_neutral_contains_not_neutral[OF bnz])
  have ale: "a \<le> fst u" and ble: "b \<le> snd u" using a b by simp_all
  have pin: "(a,b) \<in> biv_support p"
    and qin: "(fst u-a,snd u-b) \<in> biv_support q"
    using anz by (auto simp: biv_support_def)
  have split: "pair_weight rho sigma (a,b) +
    pair_weight rho sigma (fst u-a,snd u-b) = pair_weight rho sigma u"
    using pair_weight_split[OF ale ble, where rho=rho and sigma=sigma] by simp
  show ?thesis using split p[OF pin] q[OF qin] by arith
qed

lemma weighted_degree_le_of_support_bound:
  assumes bound: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
  shows "weighted_degree rho sigma p \<le> bot.Value m"
proof (cases "biv_support p = {}")
  case True
  then show ?thesis by (simp add: weighted_degree_def)
next
  case False
  have max_bound: "Max (pair_weight rho sigma ` biv_support p) \<le> m"
    by (rule Max.boundedI) (use False bound in auto)
  show ?thesis using False max_bound by (simp add: weighted_degree_def)
qed

lemma weighted_degree_ge_of_support:
  assumes u: "u \<in> biv_support p"
  shows "bot.Value (pair_weight rho sigma u) \<le> weighted_degree rho sigma p"
proof -
  have ne: "biv_support p \<noteq> {}" using u by blast
  have le: "pair_weight rho sigma u \<le> Max (pair_weight rho sigma ` biv_support p)"
    by (rule Max_ge) (use u in auto)
  show ?thesis using ne le by (simp add: weighted_degree_def)
qed

lemma weighted_degree_support_bound_of_le:
  assumes deg: "weighted_degree rho sigma p \<le> bot.Value m"
    and u: "u \<in> biv_support p"
  shows "pair_weight rho sigma u \<le> m"
proof -
  have "bot.Value (pair_weight rho sigma u) \<le> bot.Value m"
    by (rule order_trans[OF weighted_degree_ge_of_support[OF u] deg])
  then show ?thesis by simp
qed

lemma weighted_degree_le_iff_support_bound:
  "weighted_degree rho sigma p \<le> bot.Value m \<longleftrightarrow>
    (\<forall>u\<in>biv_support p. pair_weight rho sigma u \<le> m)"
  by (auto intro: weighted_degree_le_of_support_bound weighted_degree_support_bound_of_le)

lemma weighted_component_nonzero_degree_lower_bound:
  assumes nz: "weighted_component rho sigma m p \<noteq> 0"
  shows "bot.Value m \<le> weighted_degree rho sigma p"
proof -
  have "biv_support (weighted_component rho sigma m p) \<noteq> {}" using nz by simp
  then obtain u where u: "u \<in> biv_support p" and wt: "pair_weight rho sigma u = m"
    by (auto simp: weighted_component_support)
  show ?thesis
    using weighted_degree_ge_of_support[OF u, where rho=rho and sigma=sigma] wt by simp
qed

lemma weighted_degree_eq_of_bound_component:
  assumes bound: "weighted_degree rho sigma p \<le> bot.Value m"
    and nz: "weighted_component rho sigma m p \<noteq> 0"
  shows "weighted_degree rho sigma p = bot.Value m"
  by (rule antisym[OF bound weighted_component_nonzero_degree_lower_bound[OF nz]])

lemma weighted_degree_eq_of_support_bound_component:
  assumes bound: "\<And>u. u \<in> biv_support p \<Longrightarrow> pair_weight rho sigma u \<le> m"
    and nz: "weighted_component rho sigma m p \<noteq> 0"
  shows "weighted_degree rho sigma p = bot.Value m"
  by (rule weighted_degree_eq_of_bound_component[OF weighted_degree_le_of_support_bound[OF bound] nz])

lemma weighted_degree_sum_le:
  assumes fin: "finite S"
    and bound: "\<And>i u. i \<in> S \<Longrightarrow> u \<in> biv_support (f i) \<Longrightarrow> pair_weight rho sigma u \<le> m"
  shows "weighted_degree rho sigma (\<Sum>i\<in>S. f i) \<le> bot.Value m"
proof (rule weighted_degree_le_of_support_bound)
  fix u assume u: "u \<in> biv_support (\<Sum>i\<in>S. f i)"
  show "pair_weight rho sigma u \<le> m"
    by (rule biv_support_weight_sum[OF fin bound u])
qed

lemma weighted_degree_add_le:
  assumes p: "weighted_degree rho sigma p \<le> bot.Value m"
    and q: "weighted_degree rho sigma q \<le> bot.Value m"
  shows "weighted_degree rho sigma (p+q) \<le> bot.Value m"
proof (rule weighted_degree_le_of_support_bound)
  fix u assume u: "u \<in> biv_support (p+q)"
  show "pair_weight rho sigma u \<le> m"
    by (rule biv_support_weight_add[OF _ _ u])
       (auto intro: weighted_degree_support_bound_of_le[OF p]
           weighted_degree_support_bound_of_le[OF q])
qed

lemma weighted_degree_diff_le:
  assumes p: "weighted_degree rho sigma p \<le> bot.Value m"
    and q: "weighted_degree rho sigma q \<le> bot.Value m"
  shows "weighted_degree rho sigma (p-q) \<le> bot.Value m"
proof (rule weighted_degree_le_of_support_bound)
  fix u assume u: "u \<in> biv_support (p-q)"
  show "pair_weight rho sigma u \<le> m"
    by (rule biv_support_weight_diff[OF _ _ u])
       (auto intro: weighted_degree_support_bound_of_le[OF p]
           weighted_degree_support_bound_of_le[OF q])
qed

end
