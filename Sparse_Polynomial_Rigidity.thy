theory Sparse_Polynomial_Rigidity
  imports "HOL-Computational_Algebra.Polynomial" "Polynomial_Interpolation.Ring_Hom_Poly"
begin

(* Keep the established short names from HOL polynomial and carrier-ring theories. *)
hide_const (open) Ring_Hom.ring_hom
hide_fact (open) Ring_Hom.ring_hom_def Missing_Polynomial.map_poly_pCons
  Missing_Polynomial.degree_power_eq Ring_Hom_Poly.degree_map_poly

text \<open>Sparse polynomial supports, Euler derivatives, vanishing moments, scaling, real
roots, and five/six-term rigidity.\<close>

section \<open>Exponential Quadratic Rigidity\<close>

lemma finite_derivative_zeros_below_max:
  fixes f f' :: "real \<Rightarrow> real"
  assumes deriv: "\<And>x. (f has_field_derivative f' x) (at x)"
    and fin: "finite s"
    and zeros: "\<And>x. x \<in> s \<Longrightarrow> f x = 0"
  shows "\<exists>t. finite t \<and> (\<forall>y\<in>t. f' y = 0 \<and> y < Max s) \<and> card s \<le> card t + 1"
  using fin zeros
proof (induction s rule: finite_psubset_induct)
  case (psubset s)
  show ?case
  proof (cases "s = {}")
    case True
    then show ?thesis by (intro exI[of _ "{}"]) simp
  next
    case False
    let ?m = "Max s"
    let ?r = "s - {?m}"
    have m: "?m \<in> s" using psubset.hyps False by simp
    have fr: "finite ?r" using psubset.hyps by simp
    have proper: "?r \<subset> s" using m by blast
    have zr: "\<And>x. x \<in> ?r \<Longrightarrow> f x = 0" using psubset.prems by auto
    obtain t where t: "finite t" "\<forall>y\<in>t. f' y = 0 \<and> y < Max ?r"
      "card ?r \<le> card t + 1" using psubset.IH[OF proper zr] by blast
    show ?thesis
    proof (cases "?r = {}")
      case True
      have "s = {?m}" using True m by blast
      then have "card s = card {?m}" by (rule arg_cong)
      then have "card s = 1" by simp
      then show ?thesis by (intro exI[of _ "{}"]) simp
    next
      case False
      have mr: "Max ?r \<in> ?r" by (rule Max_in[OF fr False])
      have lt: "Max ?r < ?m" using Max_ge[OF psubset.hyps] mr by fastforce
      have eq: "f (Max ?r) = f ?m" using psubset.prems m mr by auto
      have cont: "continuous_on {Max ?r..?m} f"
        by (meson deriv DERIV_isCont continuous_at_imp_continuous_on)
      have dif: "\<And>x. f differentiable (at x)"
        using deriv by (auto simp: real_differentiable_def)
      obtain c where c: "Max ?r < c" "c < ?m" "DERIV f c :> 0"
        using Rolle[OF lt eq cont] dif by blast
      have dc: "f' c = 0" using DERIV_unique[OF deriv c(3)] .
      have nt: "c \<notin> t" using c t(2) by auto
      have bound: "\<forall>y\<in>insert c t. f' y = 0 \<and> y < ?m"
        using t(2) c dc lt by (auto intro: less_trans)
      have "s = insert ?m ?r" using m by auto
      then have cs: "card s = card (insert ?m ?r)" by (rule arg_cong)
      have nm: "?m \<notin> ?r" by simp
      have ci: "card (insert ?m ?r) = Suc (card ?r)" by (rule card_insert_disjoint[OF fr nm])
      have cards: "card s = card ?r + 1" using cs ci by arith
      have "card s \<le> card (insert c t) + 1" using cards t nt by simp
      show ?thesis
      proof (intro exI[of _ "insert c t"] conjI)
        show "finite (insert c t)" using t(1) by simp
        show "\<forall>y\<in>insert c t. f' y = 0 \<and> y < ?m" by (rule bound)
        show "card s \<le> card (insert c t) + 1" by fact
      qed
    qed
  qed
qed

theorem exists_finset_deriv_eq_zero:
  fixes f f' :: "real \<Rightarrow> real"
  assumes "\<And>x. (f has_field_derivative f' x) (at x)" "finite s"
    "\<And>x. x \<in> s \<Longrightarrow> f x = 0"
  shows "\<exists>t. finite t \<and> (\<forall>y\<in>t. f' y = 0) \<and> card s \<le> card t + 1"
  using finite_derivative_zeros_below_max[OF assms] by blast

theorem hasDerivAt_expQuad:
  fixes tau a0 a1 a2 c0 c1 c2 t :: real
  shows "((\<lambda>t. exp (tau*t) * (a0+a1*t+a2*t^2) - (c0+c1*t+c2*t^2))
    has_field_derivative
    (exp (tau*t) * ((tau*a0+a1)+(tau*a1+2*a2)*t+tau*a2*t^2) - (c1+2*c2*t+0*t^2))) (at t)"
  by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square)

theorem quadratic_eq_zero_of_three_zeros:
  fixes c0 c1 c2 :: real
  assumes fin: "finite s" and card: "3 \<le> card s"
    and zero: "\<And>y. y \<in> s \<Longrightarrow> c0+c1*y+c2*y^2 = 0"
  shows "c0 = 0 \<and> c1 = 0 \<and> c2 = 0"
proof -
  obtain x where x: "x \<in> s" using card card_gt_0_iff[of s] by auto
  have "card (s - {x}) = card s - 1" using fin x by simp
  then have cy: "0 < card (s - {x})" using card by arith
  then obtain y where y: "y \<in> s" "y \<noteq> x" by (auto dest!: card_gt_0_iff[THEN iffD1])
  have "card (s - {x,y}) = card s - 2" using fin x y by (simp add: card_Diff_subset)
  then have cz: "0 < card (s - {x,y})" using card by arith
  then obtain z where z: "z \<in> s" "z \<noteq> x" "z \<noteq> y" by (auto dest!: card_gt_0_iff[THEN iffD1])
  have "(x-y)*(c1+c2*(x+y)) = (c0+c1*x+c2*x^2)-(c0+c1*y+c2*y^2)" by algebra
  then have e1: "(x-y)*(c1+c2*(x+y)) = 0" using zero[OF x] zero[OF y(1)] by simp
  have "(x-z)*(c1+c2*(x+z)) = (c0+c1*x+c2*x^2)-(c0+c1*z+c2*z^2)" by algebra
  then have e2: "(x-z)*(c1+c2*(x+z)) = 0" using zero[OF x] zero[OF z(1)] by simp
  have f1: "c1+c2*(x+y) = 0" using e1 y by auto
  have f2: "c1+c2*(x+z) = 0" using e2 z by auto
  have "(y-z)*c2 = (c1+c2*(x+y))-(c1+c2*(x+z))" by algebra
  then have "(y-z)*c2 = 0" using f1 f2 by simp 
  then have c2: "c2 = 0" using z by auto
  then have c1: "c1 = 0" using f1 by simp
  show ?thesis using zero[OF x] c1 c2 by simp
qed


theorem expQuad_coeffs_eq_zero:
  fixes tau p0 p1 p2 q0 q1 q2 :: real
  assumes tau: "tau \<noteq> 0" and fin: "finite s" and card: "6 \<le> card s"
    and zero: "\<And>t. t \<in> s \<Longrightarrow> exp (tau*t)*(p0+p1*t+p2*t^2) = q0+q1*t+q2*t^2"
  shows "p0 = 0 \<and> p1 = 0 \<and> p2 = 0"
proof -
  let ?b0 = "tau*p0+p1"
  let ?b1 = "tau*p1+2*p2"
  let ?b2 = "tau*p2"
  let ?d0 = "tau*?b0+?b1"
  let ?d1 = "tau*?b1+2*?b2"
  let ?d2 = "tau*?b2"
  obtain s1 where s1: "finite s1"
    "\<forall>t\<in>s1. exp (tau*t)*(?b0+?b1*t+?b2*t^2)-(q1+2*q2*t+0*t^2) = 0"
    "card s \<le> card s1+1"
    using exists_finset_deriv_eq_zero[OF hasDerivAt_expQuad[of tau p0 p1 p2 q0 q1 q2] fin]
      zero by auto
  obtain s2 where s2: "finite s2"
    "\<forall>t\<in>s2. exp (tau*t)*(?d0+?d1*t+?d2*t^2)-(2*q2+2*0*t+0*t^2) = 0"
    "card s1 \<le> card s2+1"
    using exists_finset_deriv_eq_zero[OF hasDerivAt_expQuad[of tau "?b0" "?b1" "?b2" q1 "2*q2" 0] s1(1)]
      s1(2) by auto
  obtain s3 where s3: "finite s3"
    "\<forall>t\<in>s3. exp (tau*t)*((tau*?d0+?d1)+(tau*?d1+2*?d2)*t+(tau*?d2)*t^2)-(2*0+2*0*t+0*t^2) = 0"
    "card s2 \<le> card s3+1"
    using exists_finset_deriv_eq_zero[OF hasDerivAt_expQuad[of tau "?d0" "?d1" "?d2" "2*q2" "2*0" 0] s2(1)]
      s2(2) by auto
  have card3: "3 \<le> card s3" using card s1(3) s2(3) s3(3) by arith
  have quad: "(tau^3*p0+3*tau^2*p1+6*tau*p2)+(tau^3*p1+6*tau^2*p2)*y+(tau^3*p2)*y^2 = 0"
    if "y \<in> s3" for y
  proof -
    have "(tau*?d0+?d1)+(tau*?d1+2*?d2)*y+(tau*?d2)*y^2 = 0"
      using s3(2)[rule_format, OF that] by simp
    moreover have "(tau*?d0+?d1)+(tau*?d1+2*?d2)*y+(tau*?d2)*y^2 =
      (tau^3*p0+3*tau^2*p1+6*tau*p2)+(tau^3*p1+6*tau^2*p2)*y+(tau^3*p2)*y^2"
      by algebra
    ultimately show ?thesis by simp
  qed
  have coeff: "tau^3*p0+3*tau^2*p1+6*tau*p2 = 0 \<and> tau^3*p1+6*tau^2*p2 = 0 \<and> tau^3*p2 = 0"
    using quadratic_eq_zero_of_three_zeros[OF s3(1) card3 quad] .
  have p2: "p2 = 0" using coeff tau by auto
  have p1: "p1 = 0" using coeff tau p2 by auto
  show ?thesis using coeff tau p2 p1 by auto
qed

section \<open>Sparse Support\<close>

text \<open>Finite coefficient support, matching Lean Polynomial.support extensionally.\<close>
definition sparse_support :: "'a::zero poly \<Rightarrow> nat set" where
  "sparse_support p = {n. coeff p n \<noteq> 0}"

definition termCount :: "'a::semiring_0 poly \<Rightarrow> nat" where
  "termCount p = card (sparse_support p)"

lemma mem_sparse_support [simp]: "n \<in> sparse_support p \<longleftrightarrow> coeff p n \<noteq> 0"
  by (simp add: sparse_support_def)

lemma sparse_support_subset: "sparse_support p \<subseteq> {..degree p}"
  by (auto intro: le_degree)

lemma finite_sparse_support [simp]: "finite (sparse_support p)"
  by (rule finite_subset[OF sparse_support_subset]) simp

lemma sparse_support_empty_iff [simp]: "sparse_support p = {} \<longleftrightarrow> p = 0"
  by (auto simp: sparse_support_def intro: poly_eqI)

lemma termCount_zero [simp]: "termCount (0 :: 'a::semiring_0 poly) = 0"
  by (simp add: termCount_def sparse_support_def)

lemma termCount_pos: "p \<noteq> 0 \<Longrightarrow> 0 < termCount p"
  by (simp add: termCount_def card_gt_0_iff)

lemma sparse_support_monom:
  "sparse_support (monom a n) = (if a = 0 then {} else {n})"
  by (auto simp: sparse_support_def)

lemma termCount_monom [simp]:
  "a \<noteq> 0 \<Longrightarrow> termCount (monom a n) = 1"
  by (simp add: termCount_def sparse_support_monom)

lemma poly_sparse_support:
  fixes p :: "'a::comm_semiring_1 poly"
  shows "poly p a = (\<Sum>n\<in>sparse_support p. coeff p n * a ^ n)"
proof -
  have "(\<Sum>n\<in>{..degree p}. coeff p n * a ^ n) =
      (\<Sum>n\<in>sparse_support p. coeff p n * a ^ n)"
    by (rule sum.mono_neutral_right) (auto simp: sparse_support_def intro: le_degree)
  then show ?thesis by (simp add: poly_altdef)
qed

section \<open>Euler Coefficients\<close>

definition euler :: "'a::field poly \<Rightarrow> 'a poly" where
  "euler p = monom 1 1 * pderiv p"

lemma coeff_euler:
  "coeff (euler p) n = of_nat n * coeff p n"
  by (cases n) (simp_all add: euler_def coeff_monom_mult coeff_pderiv)

lemma coeff_euler_iterate:
  "coeff ((euler ^^ k) p) n = of_nat n ^ k * coeff p n"
  by (induction k) (simp_all add: funpow_Suc_right coeff_euler power_Suc mult.assoc)

lemma sparse_support_euler_iterate:
  "sparse_support ((euler ^^ k) p) \<subseteq> sparse_support p"
  by (auto simp: coeff_euler_iterate)

section \<open>Polynomial Scaling\<close>

text \<open>Polynomial scaling identities and power divisibility under linear
variable rescaling over arbitrary fields.\<close>

lemma coeff_comp_C_mul_X:
  fixes p :: "'a::field poly"
  shows "coeff (pcompose p [:0,c:]) n = coeff p n * c ^ n"
  by (simp add: coeff_pcompose_linear mult.commute)

lemma support_comp_C_mul_X:
  fixes p :: "'a::field poly"
  assumes hc: "c \<noteq> 0"
  shows "sparse_support (pcompose p [:0,c:]) = sparse_support p"
  using hc by (auto simp: sparse_support_def coeff_comp_C_mul_X)

lemma termCount_comp_C_mul_X:
  fixes p :: "'a::field poly"
  assumes hc: "c \<noteq> 0"
  shows "termCount (pcompose p [:0,c:]) = termCount p"
  by (simp only: termCount_def support_comp_C_mul_X[OF hc])

lemma comp_C_mul_X_comp_C_inv_mul_X:
  fixes p :: "'a::field poly"
  assumes hc: "c \<noteq> 0"
  shows "pcompose (pcompose p [:0,c:]) [:0,inverse c:] = p"
proof -
  have linear: "pcompose [:0,c:] [:0,inverse c:] = [:0,1:]"
    using hc by (simp add: pcompose_pCons)
  show ?thesis by (simp only: pcompose_assoc[symmetric] linear pcompose_idR)
qed

lemma X_sub_C_comp_C_mul_X:
  fixes a c :: "'a::field"
  assumes hc: "c \<noteq> 0"
  shows "pcompose [:-a,1:] [:0,c:] = [:c:] * [:- (a / c),1:]"
  using hc by (simp add: pcompose_pCons field_simps)

lemma pow_dvd_comp_C_mul_X:
  fixes S :: "'a::field poly"
  assumes hc: "c \<noteq> 0"
    and h: "[:-a,1:] ^ m dvd S"
  shows "[:- (a / c),1:] ^ m dvd pcompose S [:0,c:]"
proof -
  obtain q where S: "S = [:-a,1:] ^ m * q"
    using h by (auto simp: dvd_def)
  have "pcompose S [:0,c:] =
      ([:c:] * [:- (a / c),1:]) ^ m * pcompose q [:0,c:]"
    by (simp only: S pcompose_mult Ring_Hom_Poly.pcompose_hom.hom_power X_sub_C_comp_C_mul_X[OF hc])
  also have "\<dots> = [:- (a / c),1:] ^ m * ([:c:] ^ m * pcompose q [:0,c:])"
    by (simp only: power_mult_distrib mult_ac)
  finally show ?thesis by (auto simp: dvd_def)
qed

lemma natDegree_comp_C_mul_X:
  fixes p :: "'a::field poly"
  assumes hc: "c \<noteq> 0"
  shows "degree (pcompose p [:0,c:]) = degree p"
  using hc by (simp add: degree_pcompose)

lemma eval_zero_comp_C_mul_X:
  fixes p :: "'a::field poly"
  shows "poly (pcompose p [:0,c:]) 0 = poly p 0"
  by (simp add: poly_pcompose)

section \<open>Support Test Polynomial\<close>

text \<open>The finite-set adapter for the source test polynomial.  Natural
  casts need be injective only for the final nonvanishing lemma.\<close>

definition testPoly :: "nat set \<Rightarrow> 'a::field poly" where
  "testPoly T = (\<Prod>m\<in>T. ([:0, 1:] - [:of_nat m:]))"

lemma natDegree_testPoly_le:
  fixes T :: "nat set"
  assumes "finite T"
  shows "degree (testPoly T :: 'a::field poly) \<le> card T"
proof -
  have "degree (testPoly T :: 'a poly) \<le>
      (\<Sum>m\<in>T. degree ([:0, 1:] - [:of_nat m:] :: 'a poly))"
    unfolding testPoly_def
    using degree_prod_sum_le[OF assms,
      of "\<lambda>m. ([:0, 1:] - [:of_nat m:] :: 'a poly)"]
    by simp
  also have "... = card T" by simp
  finally show ?thesis .
qed

lemma eval_testPoly:
  fixes T :: "nat set"
  assumes "finite T"
  shows "poly (testPoly T :: 'a::field poly) (of_nat n) =
    (\<Prod>m\<in>T. (of_nat n - of_nat m))"
  by (simp add: testPoly_def poly_prod)

lemma eval_testPoly_eq_zero:
  fixes T :: "nat set"
  assumes "finite T" "n \<in> T"
  shows "poly (testPoly T :: 'a::field poly) (of_nat n) = 0"
  using assms by (auto simp: eval_testPoly)

lemma eval_testPoly_ne_zero:
  fixes T :: "nat set"
  assumes "finite T" "n \<notin> T"
  shows "poly (testPoly T :: 'a::field_char_0 poly) (of_nat n) \<noteq> 0"
  using assms by (auto simp: eval_testPoly)

section \<open>Dixmier Mass Six Real Roots\<close>

text \<open>Real-root counting and sign-change bounds for sparse real polynomials.\<close>

lemma exists_isRoot_of_odd_natDegree:
  fixes p :: "real poly"
  assumes hp: "odd (degree p)"
  shows "\<exists>x. poly p x = 0"
proof -
  have positive_lead_case: "\<exists>x. poly q x = 0"
    if hq: "odd (degree q)" and hlc: "0 < lead_coeff q"
    for q :: "real poly"
  proof -
    let ?r = "- pcompose q [:0,-1:]"
    have deg: "degree (pcompose q [:0,-1:]) = degree q"
      by (rule natDegree_comp_C_mul_X) simp
    have lc: "lead_coeff ?r = lead_coeff q"
      using hq by (simp add: lead_coeff_minus deg coeff_comp_C_mul_X)
    have rlc: "0 < lead_coeff ?r" using hlc lc by simp
    obtain a where ha: "\<forall>x\<ge>a. lead_coeff ?r \<le> poly ?r x"
      using poly_pinfty_gt_lc[OF rlc] by blast
    obtain b where hb: "\<forall>x\<ge>b. lead_coeff q \<le> poly q x"
      using poly_pinfty_gt_lc[OF hlc] by blast
    let ?t = "max 1 (max a b)"
    have tpos: "0 < ?t" by simp
    have rb: "lead_coeff q \<le> poly q ?t"
      by (rule hb[rule_format]) simp
    have lb: "lead_coeff ?r \<le> poly ?r ?t"
      by (rule ha[rule_format]) simp
    have right: "0 < poly q ?t" using rb hlc by linarith
    have left: "poly q (-?t) < 0"
      using lb hlc lc by (simp add: poly_pcompose; linarith)
    obtain x where "poly q x = 0"
      using poly_IVT_pos[of "-?t" ?t q] left right tpos by auto
    then show ?thesis by blast
  qed
  have p0: "p \<noteq> 0" using hp by auto
  have lc0: "lead_coeff p \<noteq> 0" using p0 by simp
  show ?thesis
  proof (cases "0 < lead_coeff p")
    case True
    then show ?thesis by (rule positive_lead_case[OF hp])
  next
    case False
    have nlc: "0 < lead_coeff (-p)"
      using False lc0 by (simp only: lead_coeff_minus; linarith)
    have nodd: "odd (degree (-p))" using hp by simp
    have "\<exists>x. poly (-p) x = 0" by (rule positive_lead_case[OF nodd nlc])
    then show ?thesis by simp
  qed
qed

lemma even_natDegree_of_forall_not_isRoot:
  fixes p :: "real poly"
  assumes h: "\<forall>x. poly p x \<noteq> 0"
  shows "even (degree p)"
  using h exists_isRoot_of_odd_natDegree[of p] by blast

lemma not_isRoot_of_pos:
  fixes F :: "real poly" and gamma :: real
  assumes hF0: "poly F 0 < 0"
    and hslope: "\<forall>g. poly F g = 0 \<longrightarrow> g * poly (pderiv F) g < 0"
    and hgamma: "0 < gamma"
  shows "poly F gamma \<noteq> 0"
proof
  assume hroot: "poly F gamma = 0"
  have F0: "F \<noteq> 0" using hF0 by auto
  let ?P = "{x. poly F x = 0 \<and> 0 < x}"
  have fin: "finite ?P"
    by (rule finite_subset[OF _ poly_roots_finite[OF F0]]) auto
  have nonempty: "?P \<noteq> {}" using hroot hgamma by auto
  define g where "g = Min ?P"
  have mem: "g \<in> ?P" unfolding g_def by (rule Min_in[OF fin nonempty])
  then have groot: "poly F g = 0" and gpos: "0 < g" by auto
  have minimal: "g \<le> x" if "poly F x = 0" "0 < x" for x
    using that unfolding g_def by (intro Min_le[OF fin]) auto
  obtain G where factor: "F = [:-g,1:] * G"
    using groot by (auto simp: poly_eq_0_iff_dvd dvd_def)
  have deriv: "poly (pderiv F) g = poly G g"
    by (subst factor, subst pderiv_mult) (simp add: pderiv_pCons)
  have radial: "g * poly (pderiv F) g < 0" using hslope groot by blast
  have Gneg: "poly G g < 0"
    using radial gpos by (auto simp: deriv mult_less_0_iff)
  have at0: "poly F 0 = -g * poly G 0" by (simp add: factor)
  have Gpos: "0 < poly G 0" using hF0 gpos unfolding at0 mult_less_0_iff by auto
  obtain x where xpos: "0 < x" and xless: "x < g" and xroot: "poly G x = 0"
    using poly_IVT_neg[OF gpos Gpos Gneg] by blast
  have "poly F x = 0" by (simp add: factor xroot)
  then have "g \<le> x" by (rule minimal[OF _ xpos])
  with xless show False by simp
qed

lemma forall_not_isRoot_of_slope_neg:
  fixes F :: "real poly"
  assumes hF0: "poly F 0 < 0"
    and hslope: "\<forall>g. poly F g = 0 \<longrightarrow> g * poly (pderiv F) g < 0"
  shows "\<forall>gamma. poly F gamma \<noteq> 0"
proof (intro allI notI)
  fix gamma
  assume hroot: "poly F gamma = 0"
  consider "gamma < 0" | "gamma = 0" | "0 < gamma" by linarith
  then show False
  proof cases
    case 1
    let ?H = "pcompose F [:0,-1:]"
    have H0: "poly ?H 0 < 0" using hF0 by (simp add: poly_pcompose)
    have Hslope: "\<forall>y. poly ?H y = 0 \<longrightarrow> y * poly (pderiv ?H) y < 0"
    proof (intro allI impI)
      fix y
      assume "poly ?H y = 0"
      then have root: "poly F (-y) = 0" by (simp add: poly_pcompose)
      have "(-y) * poly (pderiv F) (-y) < 0" using hslope root by blast
      then show "y * poly (pderiv ?H) y < 0"
        by (simp add: pderiv_pcompose pderiv_pCons poly_pcompose)
    qed
    have "poly ?H (-gamma) \<noteq> 0"
      by (rule not_isRoot_of_pos[OF H0 Hslope]) (use 1 in simp)
    with hroot show False by (simp add: poly_pcompose)
  next
    case 2
    with hF0 hroot show False by simp
  next
    case 3
    with not_isRoot_of_pos[OF hF0 hslope] hroot show False by blast
  qed
qed

lemma exists_map_ofReal_eq:
  fixes p :: "complex poly"
  assumes h: "\<forall>n. Im (coeff p n) = 0"
  shows "\<exists>q :: real poly. map_poly of_real q = p"
proof -
  have "map_poly of_real (map_poly Re p) = p"
    by (rule poly_eqI) (use h in \<open>simp add: coeff_map_poly complex_eq_iff\<close>)
  then show ?thesis by blast
qed

section \<open>Euler Divisibility\<close>

text \<open>The product and power derivative rules used here are valid over every
field, including positive characteristic.  No degree-of-derivative or root-order
lemma is needed.\<close>

theorem pow_dvd_euler:
  fixes a :: "'a::field" and p :: "'a poly" and m :: nat
  assumes "([:0, 1:] - [:a:]) ^ (m + 1) dvd p"
  shows "([:0, 1:] - [:a:]) ^ m dvd euler p"
proof -
  let ?L = "[:0, 1:] - [:a:]"
  from assms obtain q where p: "p = ?L ^ Suc m * q"
    by (auto simp: dvd_def)
  have power: "?L ^ m dvd ?L ^ Suc m"
    unfolding power_Suc by (rule dvd_triv_right)
  have derivative: "?L ^ m dvd pderiv (?L ^ Suc m)"
    unfolding pderiv_power_Suc
    by (intro dvd_mult2 dvd_smult dvd_refl)
  have "?L ^ m dvd pderiv p"
    unfolding p pderiv_mult
    by (intro dvd_add dvd_mult2[OF power] dvd_mult[OF derivative])
  then show ?thesis
    unfolding euler_def by (rule dvd_mult)
qed

theorem pow_dvd_euler_iterate:
  fixes a :: "'a::field" and p :: "'a poly" and m k :: nat
  assumes "([:0, 1:] - [:a:]) ^ m dvd p"
  shows "([:0, 1:] - [:a:]) ^ (m - k) dvd (euler ^^ k) p"
proof (induction k)
  case 0
  then show ?case using assms by simp
next
  case (Suc k)
  show ?case
  proof (cases "k < m")
    case True
    have exponent: "m - k = (m - Suc k) + 1"
      using True by arith
    from Suc.IH have
      "([:0, 1:] - [:a:]) ^ ((m - Suc k) + 1) dvd (euler ^^ k) p"
      by (simp only: exponent)
    from pow_dvd_euler[OF this] show ?thesis by simp
  next
    case False
    then have "m - Suc k = 0" by arith
    then show ?thesis by simp
  qed
qed

section \<open>Support Subset Products\<close>

lemma sum_testPoly_sdiff:
  fixes w :: "nat \<Rightarrow> 'a::field"
  assumes fin: "finite N" and sub: "U \<subseteq> N"
  shows "(\<Sum>m\<in>N. w m * poly (testPoly (N-U)) (of_nat m)) =
    (\<Sum>m\<in>U. w m * poly (testPoly (N-U)) (of_nat m))"
  by (rule sum.mono_neutral_right[OF fin sub])
    (use fin in \<open>auto simp: eval_testPoly_eq_zero\<close>)

lemma prod_erase_eq_eval_testPoly_mul:
  fixes N U :: "nat set"
  assumes fin: "finite N" and sub: "U \<subseteq> N" and kin: "k \<in> U"
  shows "(\<Prod>m\<in>N-{k}. (of_nat k - of_nat m :: 'a::field)) =
    poly (testPoly (N-U)) (of_nat k) *
      (\<Prod>m\<in>U-{k}. (of_nat k - of_nat m))"
proof -
  have finiteU: "finite U" using sub fin by (rule finite_subset)
  have eq: "N-{k} = (N-U) \<union> (U-{k})" using sub kin by blast
  have disj: "(N-U) \<inter> (U-{k}) = {}" by blast
  show ?thesis
    unfolding eq
    using fin finiteU disj
    by (simp add: prod.union_disjoint eval_testPoly)
qed

section \<open>Triple Set Helpers\<close>

lemma sum_triple:
  fixes f :: "nat \<Rightarrow> 'a::comm_monoid_add"
  assumes "a \<noteq> b" "a \<noteq> c" "b \<noteq> c"
  shows "(\<Sum>m\<in>{a,b,c}. f m) = f a + f b + f c"
  using assms by (simp add: add.assoc)

lemma erase_triple_fst:
  assumes "a \<noteq> b" "a \<noteq> c"
  shows "({a,b,c}::nat set) - {a} = {b,c}"
  using assms by auto

lemma erase_triple_snd:
  assumes "a \<noteq> b" "b \<noteq> c"
  shows "({a,b,c}::nat set) - {b} = {a,c}"
  using assms by auto

lemma erase_triple_thd:
  assumes "a \<noteq> c" "b \<noteq> c"
  shows "({a,b,c}::nat set) - {c} = {a,b}"
  using assms by auto

section \<open>Vanishing Moments\<close>

lemma poly_euler_iterate_support:
  "poly ((euler ^^ k) S) a =
    (\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * of_nat n ^ k)"
proof -
  have "(\<Sum>n\<in>sparse_support S. coeff ((euler ^^ k) S) n * a ^ n) =
    (\<Sum>n\<in>sparse_support ((euler ^^ k) S). coeff ((euler ^^ k) S) n * a ^ n)"
    by (rule sum.mono_neutral_right)
      (auto intro: sparse_support_euler_iterate[THEN subsetD])
  then show ?thesis
    by (simp add: poly_sparse_support coeff_euler_iterate algebra_simps)
qed

lemma sum_coeff_pow_mul_eq_zero:
  fixes S :: "'a::field poly"
  assumes h: "([:0,1:] - [:a:]) ^ m dvd S" and hk: "k < m"
  shows "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * of_nat n ^ k) = 0"
proof -
  have d: "([:0,1:] - [:a:]) ^ (m-k) dvd (euler ^^ k) S"
    by (rule pow_dvd_euler_iterate[OF h])
  obtain q where q: "(euler ^^ k) S = ([:0,1:] - [:a:]) ^ (m-k) * q"
    using d by (elim dvdE)
  have "poly ((euler ^^ k) S) a = 0"
    using hk by (simp add: q poly_mult poly_power)
  then show ?thesis by (simp add: poly_euler_iterate_support)
qed

lemma moment_eq_zero:
  fixes S g :: "'a::field poly"
  assumes h: "([:0,1:] - [:a:]) ^ m dvd S" and hg: "degree g < m"
  shows "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * poly g (of_nat n)) = 0"
proof -
  have "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * poly g (of_nat n)) =
    (\<Sum>k\<le>degree g. coeff g k *
      (\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * of_nat n ^ k))"
    unfolding poly_altdef
    by (simp only: sum_distrib_left, subst sum.swap)
      (simp add: sum_distrib_left mult_ac)
  also have "... = 0"
    by (rule sum.neutral) (use hg in \<open>auto simp: sum_coeff_pow_mul_eq_zero[OF h]\<close>)
  finally show ?thesis .
qed

section \<open>Six Node Moment Kernel\<close>

lemma exists_affine_of_moments:
  fixes w :: "nat \<Rightarrow> 'a::field_char_0"
  assumes fin: "finite N" and hN: "card N = 6" and h0: "0 \<in> N"
    and hw: "\<And>g :: 'a poly. degree g < 4 \<Longrightarrow>
      (\<Sum>m\<in>N. w m * poly g (of_nat m)) = 0"
  shows "\<exists>A B :: 'a. \<forall>n\<in>N.
    w n * (\<Prod>m\<in>N-{n}. (of_nat n - of_nat m)) = A + B * of_nat n"
proof -
  have notsub: "\<not> N \<subseteq> {0}"
  proof
    assume sub0: "N \<subseteq> {0}"
    have "card N \<le> card {0::nat}" by (rule card_mono) (simp_all add: sub0)
    with hN show False by simp
  qed
  then obtain n1 where hn1: "n1 \<in> N" and hn10: "n1 \<noteq> 0" by blast
  have nz: "(of_nat n1 :: 'a) \<noteq> 0" using hn10 by simp
  let ?D = "\<lambda>n. (\<Prod>m\<in>N-{n}. (of_nat n - of_nat m :: 'a))"
  let ?A = "w 0 * ?D 0"
  let ?B = "(w n1 * ?D n1 - ?A) / of_nat n1"
  have Bn: "?B * of_nat n1 = w n1 * ?D n1 - ?A"
    using nz by simp
  have affine: "\<And>n. n \<in> N \<Longrightarrow> w n * ?D n = ?A + ?B * of_nat n"
  proof -
    fix n
    assume hn: "n \<in> N"
    show "w n * ?D n = ?A + ?B * of_nat n"
    proof (cases "n=0")
      case True
      then show ?thesis by simp
    next
      case n0: False
      show ?thesis
      proof (cases "n=n1")
        case True
        then show ?thesis using Bn by simp
      next
        case nn1: False
        let ?U = "{0,n1,n}"
        let ?T = "N-?U"
        let ?g = "testPoly ?T :: 'a poly"
        have sub: "?U \<subseteq> N" using h0 hn1 hn by blast
        have finiteT: "finite ?T" using fin by simp
        have cardU: "card ?U = 3" using n0 nn1 hn10 by simp
        have cardT: "card ?T = 3" using hN sub cardU
          by (simp add: card_Diff_subset)
        have dg: "degree ?g < 4"
          using natDegree_testPoly_le[OF finiteT, where 'a='a] cardT by linarith
        have rel: "w 0 * poly ?g 0 + w n1 * poly ?g (of_nat n1) + w n * poly ?g (of_nat n) = 0"
        proof -
          have "(\<Sum>m\<in>N. w m * poly ?g (of_nat m)) =
              (\<Sum>m\<in>?U. w m * poly ?g (of_nat m))"
            by (rule sum_testPoly_sdiff[OF fin sub])
          moreover have "(\<Sum>m\<in>?U. w m * poly ?g (of_nat m)) =
              w 0 * poly ?g 0 + w n1 * poly ?g (of_nat n1) + w n * poly ?g (of_nat n)"
            using n0 nn1 hn10 by (simp add: add.assoc)
          ultimately show ?thesis using hw[OF dg] by simp
        qed
        have D0: "?D 0 = poly ?g 0 * ((0 - of_nat n1) * (0 - of_nat n))"
          using prod_erase_eq_eval_testPoly_mul[OF fin sub, of 0, where 'a='a]
            n0 nn1 hn10
          by (simp add: erase_triple_fst)
        have D1: "?D n1 = poly ?g (of_nat n1) *
            (of_nat n1 * (of_nat n1 - of_nat n))"
          using prod_erase_eq_eval_testPoly_mul[OF fin sub, of n1, where 'a='a]
            n0 nn1 hn10
          by (simp add: erase_triple_snd)
        have Dn: "?D n = poly ?g (of_nat n) *
            (of_nat n * (of_nat n - of_nat n1))"
          using prod_erase_eq_eval_testPoly_mul[OF fin sub, of n, where 'a='a]
            n0 nn1 hn10
          by (simp add: erase_triple_thd)
        have identity: "of_nat n1 * (w n * ?D n) -
              (of_nat n1 * ?A + (w n1 * ?D n1 - ?A) * of_nat n) =
            of_nat n1 * of_nat n * (of_nat n - of_nat n1) *
              (w 0 * poly ?g 0 + w n1 * poly ?g (of_nat n1) + w n * poly ?g (of_nat n))"
          unfolding D0 D1 Dn by algebra
        have key: "of_nat n1 * (w n * ?D n) =
            of_nat n1 * ?A + (w n1 * ?D n1 - ?A) * of_nat n"
          using identity rel by simp
        have "of_nat n1 * (w n * ?D n - (?A + ?B * of_nat n)) =
            (of_nat n1 * (w n * ?D n) -
              (of_nat n1 * ?A + (w n1 * ?D n1 - ?A) * of_nat n)) +
              of_nat n * ((w n1 * ?D n1 - ?A) - ?B * of_nat n1)"
          by algebra
        also have "... = 0" by (simp only: key Bn; simp)
        finally show ?thesis using nz by simp
      qed
    qed
  qed
  show ?thesis by (rule exI[of _ ?A], rule exI[of _ ?B], rule ballI, rule affine, assumption)
qed

section \<open>Sparse Power Divisibility\<close>

lemma pow_dvd_imp_lt_termCount:
  fixes S :: "'a::field_char_0 poly"
  assumes hS: "S \<noteq> 0" and ha: "a \<noteq> 0"
    and hdvd: "([:0,1:] - [:a:]) ^ m dvd S"
  shows "m < termCount S"
proof (rule ccontr)
  assume "\<not> m < termCount S"
  then have le: "termCount S \<le> m" by simp
  obtain n0 where hn: "n0 \<in> sparse_support S"
    using hS sparse_support_empty_iff by blast
  let ?T = "sparse_support S - {n0}"
  let ?g = "testPoly ?T :: 'a poly"
  have fin: "finite ?T" by simp
  have cardlt: "card ?T < termCount S"
    using hn termCount_pos[OF hS]
    by (simp add: termCount_def card_Diff_singleton_if)
  have hg: "degree ?g < m"
    using natDegree_testPoly_le[OF fin, where 'a='a] cardlt le by linarith
  have mom: "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * poly ?g (of_nat n)) = 0"
    by (rule moment_eq_zero[OF hdvd hg])
  have single: "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * poly ?g (of_nat n)) =
    coeff S n0 * a ^ n0 * poly ?g (of_nat n0)"
    proof -
    have "(\<Sum>n\<in>sparse_support S. coeff S n * a ^ n * poly ?g (of_nat n)) =
      (\<Sum>n\<in>{n0}. coeff S n * a ^ n * poly ?g (of_nat n))"
      by (rule sum.mono_neutral_right)
        (use hn fin in \<open>auto simp: eval_testPoly_eq_zero\<close>)
    then show ?thesis by simp
  qed
  have nonzero: "coeff S n0 * a ^ n0 * poly ?g (of_nat n0) \<noteq> 0"
    using hn ha eval_testPoly_ne_zero[OF fin, of n0] by simp
  show False using mom single nonzero by simp
qed

section \<open>Complex Norm Square Bridge\<close>

text \<open>Lean Complex.normSq is represented by norm squared.\<close>
lemma norm_sq_Re_Im:
  "norm z ^ 2 = Re z ^ 2 + Im z ^ 2"
  by (simp add: norm_complex_def)

lemma norm_sq_mult:
  "norm (z * w :: complex) ^ 2 = norm z ^ 2 * norm w ^ 2"
  by (simp add: norm_mult power_mult_distrib)

lemma norm_sq_power:
  "norm (z ^ n :: complex) ^ 2 = (norm z ^ 2) ^ n"
  by (simp add: norm_power power_mult[symmetric] mult.commute)

lemma cnj_eq_self_iff_Im_zero:
  "cnj z = z \<longleftrightarrow> Im z = 0"
  by (simp add: complex_eq_iff)

lemma real_Re_of_cnj_fixed:
  "cnj z = z \<Longrightarrow> of_real (Re z) = z"
  by (simp add: cnj_eq_self_iff_Im_zero complex_eq_iff)

lemma norm_sq_affine:
  fixes a :: real and B :: complex and n :: nat
  shows "norm (of_real a + B * of_nat n) ^ 2 =
    a ^ 2 + 2 * a * Re B * of_nat n + (Re B ^ 2 + Im B ^ 2) * (of_nat n :: real) ^ 2"
  by (simp add: norm_sq_Re_Im; algebra)

section \<open>Sparse Root Order\<close>

text \<open>The bridge is restricted to nonzero polynomials. No convention for order of zero is used.\<close>
lemma nonzero_root_multiplicity_bridge:
  fixes S :: "'a::field poly"
  assumes "S \<noteq> 0"
  shows "([:0,1:] - [:a:]) ^ m dvd S \<longleftrightarrow> m \<le> Polynomial.order a S"
  using assms by (simp add: Polynomial.order_divides)

lemma rootMultiplicity_lt_termCount:
  fixes S :: "'a::field_char_0 poly"
  assumes "S \<noteq> 0" "a \<noteq> 0"
  shows "Polynomial.order a S < termCount S"
  by (rule pow_dvd_imp_lt_termCount[OF assms])
    (simp add: Polynomial.order_divides assms)

section \<open>Five Term Rigidity\<close>

lemma eq_of_five_terms:
  fixes S :: "'a::field_char_0 poly"
  assumes h5: "termCount S = 5" and h0: "coeff S 0 \<noteq> 0"
    and hrig: "\<And>z :: 'a. (\<And>n. n \<in> sparse_support S \<Longrightarrow> z ^ n = 1) \<Longrightarrow> z = 1"
    and hb: "b \<noteq> 0"
    and ha4: "([:0,1:] - [:a:]) ^ 4 dvd S"
    and hb4: "([:0,1:] - [:b:]) ^ 4 dvd S"
  shows "a = b"
proof -
  have h0s: "0 \<in> sparse_support S" using h0 by simp
  have key: "\<And>n. n \<in> sparse_support S \<Longrightarrow> a ^ n = b ^ n"
  proof -
    fix n
    assume hn: "n \<in> sparse_support S"
    show "a ^ n = b ^ n"
    proof (cases "n=0")
      case True
      then show ?thesis by simp
    next
      case False
      let ?U = "{0,n}"
      let ?T = "sparse_support S - ?U"
      let ?g = "testPoly ?T :: 'a poly"
      have sub: "?U \<subseteq> sparse_support S" using h0s hn by blast
      have fin: "finite ?T" by simp
      have card: "card ?T = 3"
        using h5 False sub
        by (simp add: termCount_def card_Diff_subset)
      have deg: "degree ?g < 4"
        using natDegree_testPoly_le[OF fin, where 'a='a] card by linarith
      have evalnz: "poly ?g (of_nat n) \<noteq> 0"
        by (rule eval_testPoly_ne_zero[OF fin]) simp
      have reduce: "\<And>x :: 'a. (\<Sum>m\<in>sparse_support S.
          coeff S m * x ^ m * poly ?g (of_nat m)) =
        coeff S 0 * poly ?g 0 + coeff S n * x ^ n * poly ?g (of_nat n)"
      proof -
        fix x :: 'a
        have "(\<Sum>m\<in>sparse_support S. coeff S m * x ^ m * poly ?g (of_nat m)) =
            (\<Sum>m\<in>?U. coeff S m * x ^ m * poly ?g (of_nat m))"
          by (rule sum_testPoly_sdiff[OF finite_sparse_support sub])
        also have "... = coeff S 0 * poly ?g 0 + coeff S n * x ^ n * poly ?g (of_nat n)"
          using False by simp
        finally show "(\<Sum>m\<in>sparse_support S. coeff S m * x ^ m * poly ?g (of_nat m)) =
          coeff S 0 * poly ?g 0 + coeff S n * x ^ n * poly ?g (of_nat n)" .
      qed
      have ma: "coeff S 0 * poly ?g 0 + coeff S n * a ^ n * poly ?g (of_nat n) = 0"
        using moment_eq_zero[OF ha4 deg] by (simp only: reduce)
      have mb: "coeff S 0 * poly ?g 0 + coeff S n * b ^ n * poly ?g (of_nat n) = 0"
        using moment_eq_zero[OF hb4 deg] by (simp only: reduce)
      have eq: "coeff S n * a ^ n * poly ?g (of_nat n) = coeff S n * b ^ n * poly ?g (of_nat n)"
        using ma mb by (metis add_left_cancel)
      show ?thesis using eq evalnz hn by simp
    qed
  qed
  have ratio: "a / b = 1"
  proof (rule hrig)
    fix n
    assume "n \<in> sparse_support S"
    then show "(a / b) ^ n = 1" using hb key[of n] by (simp add: power_divide)
  qed
  then show ?thesis using hb by simp
qed

section \<open>Six Term Complex Core\<close>

lemma normSq_eq_one_and_coeff_mul_pow_eq_conj:
  fixes S :: "complex poly"
  assumes h6: "termCount S = 6" and h1: "coeff S 0 = 1"
    and hrig: "\<And>z :: complex. (\<And>n. n \<in> sparse_support S \<Longrightarrow> z ^ n = 1) \<Longrightarrow> z = 1"
    and hone: "([:0,1:] - [:1:]) ^ 4 dvd S"
    and hbeta: "([:0,1:] - [:beta:]) ^ 4 dvd S" and hb1: "beta \<noteq> 1"
  shows "norm beta ^ 2 = 1 \<and> (\<forall>n. coeff S n * beta ^ n = cnj (coeff S n))"
proof -
  let ?N = "sparse_support S"
  let ?D = "\<lambda>n. (\<Prod>m\<in>?N-{n}. (of_nat n - of_nat m :: complex))"
  have fin: "finite ?N" by simp
  have h0: "0 \<in> ?N" using h1 by simp
  have cardN: "card ?N = 6" using h6 by (simp add: termCount_def)
  have hb0: "beta \<noteq> 0"
  proof
    assume "beta = 0"
    then obtain q where q: "S = ([:0,1:] :: complex poly)^4 * q"
      using hbeta by (auto simp: dvd_def)
    have "poly S 0 = 0" by (simp add: q poly_mult poly_power)
    with h1 show False by (simp add: poly_0_coeff_0)
  qed
  have Dnz: "\<And>n. n \<in> ?N \<Longrightarrow> ?D n \<noteq> 0" by auto
  have Dcnj: "\<And>n. cnj (?D n) = ?D n" by simp
  have ex: "\<exists>A B :: complex. \<forall>n\<in>?N. coeff S n * ?D n = A + B * of_nat n"
  proof (rule exists_affine_of_moments[OF fin cardN h0])
    fix g :: "complex poly"
    assume "degree g < 4"
    then show "(\<Sum>m\<in>?N. coeff S m * poly g (of_nat m)) = 0"
      using moment_eq_zero[OF hone] by simp
  qed
  then obtain A B where AB: "\<And>n. n \<in> ?N \<Longrightarrow> coeff S n * ?D n = A + B * of_nat n" by blast
  have ex': "\<exists>A' B' :: complex. \<forall>n\<in>?N. (coeff S n * beta ^ n) * ?D n = A' + B' * of_nat n"
  proof (rule exists_affine_of_moments[OF fin cardN h0])
    fix g :: "complex poly"
    assume "degree g < 4"
    then show "(\<Sum>m\<in>?N. coeff S m * beta ^ m * poly g (of_nat m)) = 0"
      by (rule moment_eq_zero[OF hbeta])
  qed
  then obtain A' B' where AB': "\<And>n. n \<in> ?N \<Longrightarrow> (coeff S n * beta ^ n) * ?D n = A' + B' * of_nat n"
    by blast
  have A: "A = ?D 0" using AB[OF h0] h1 by simp
  have A': "A' = ?D 0" using AB'[OF h0] h1 by simp
  let ?r = "Re (?D 0)"
  have rD: "of_real ?r = ?D 0" using real_Re_of_cnj_fixed[OF Dcnj] .
  have rnz: "?r \<noteq> 0"
  proof
    assume rz: "?r = 0"
    have "?D 0 = 0" using rD rz by (metis of_real_0)
    with Dnz[OF h0] show False by contradiction
  qed
  have SD: "\<And>n. n \<in> ?N \<Longrightarrow> coeff S n * ?D n = of_real ?r + B * of_nat n"
    using AB A rD by simp
  have rel: "\<And>n. n \<in> ?N \<Longrightarrow>
    beta ^ n * (of_real ?r + B * of_nat n) = of_real ?r + B' * of_nat n"
  proof -
    fix n
    assume hn: "n \<in> ?N"
    have "beta ^ n * (of_real ?r + B * of_nat n) = (coeff S n * beta ^ n) * ?D n"
      unfolding SD[OF hn, symmetric] by algebra
    also have "... = of_real ?r + B' * of_nat n" using AB'[OF hn] A' rD by simp
    finally show "beta ^ n * (of_real ?r + B * of_nat n) = of_real ?r + B' * of_nat n" .
  qed
  have NR: "\<And>n. n \<in> ?N \<Longrightarrow>
    (norm beta ^ 2) ^ n * (?r ^ 2 + 2 * ?r * Re B * of_nat n +
      (Re B ^ 2 + Im B ^ 2) * (of_nat n :: real) ^ 2) =
    ?r ^ 2 + 2 * ?r * Re B' * of_nat n + (Re B' ^ 2 + Im B' ^ 2) * (of_nat n :: real) ^ 2"
  proof -
    fix n
    assume hn: "n \<in> ?N"
    have "norm (beta ^ n * (of_real ?r + B * of_nat n)) ^ 2 =
      norm (of_real ?r + B' * of_nat n) ^ 2" using rel[OF hn] by simp
    then show "(norm beta ^ 2) ^ n * (?r ^ 2 + 2 * ?r * Re B * of_nat n +
      (Re B ^ 2 + Im B ^ 2) * (of_nat n :: real) ^ 2) =
      ?r ^ 2 + 2 * ?r * Re B' * of_nat n + (Re B' ^ 2 + Im B' ^ 2) * (of_nat n :: real) ^ 2"
      by (simp only: norm_sq_mult norm_sq_power norm_sq_affine)
  qed
  let ?R = "(of_nat :: nat \<Rightarrow> real) ` ?N"
  have finR: "finite ?R" by simp
  have cardR: "card ?R = 6"
    using cardN by (simp add: card_image inj_on_def)
  have normone: "norm beta ^ 2 = 1"
  proof (rule ccontr)
    assume notone: "norm beta ^ 2 \<noteq> 1"
    have pos: "0 < norm beta ^ 2" using hb0 by simp
    have tau: "ln (norm beta ^ 2) \<noteq> 0" using pos notone by simp
    have vanish: "?r ^ 2 = 0 \<and> 2 * ?r * Re B = 0 \<and> Re B ^ 2 + Im B ^ 2 = 0"
    proof (rule expQuad_coeffs_eq_zero[OF tau finR])
      show "6 \<le> card ?R" using cardR by simp
      fix t
      assume "t \<in> ?R"
      then obtain n where hn: "n \<in> ?N" and t: "t = of_nat n" by blast
      have exponential: "exp (ln (norm beta ^ 2) * of_nat n) = (norm beta ^ 2) ^ n"
        using pos by (simp add: exp_of_nat2_mult)
      show "exp (ln (norm beta ^ 2) * t) * (?r ^ 2 + 2 * ?r * Re B * t + (Re B ^ 2 + Im B ^ 2) * t ^ 2) =
        ?r ^ 2 + 2 * ?r * Re B' * t + (Re B' ^ 2 + Im B' ^ 2) * t ^ 2"
        using NR[OF hn] by (simp only: t exponential)
    qed
    then show False using rnz by simp
  qed
  have Q: "\<And>t. t \<in> ?R \<Longrightarrow>
    0 + (2 * ?r * (Re B - Re B')) * t +
      ((Re B ^ 2 + Im B ^ 2) - (Re B' ^ 2 + Im B' ^ 2)) * t ^ 2 = 0"
  proof -
    fix t
    assume "t \<in> ?R"
    then obtain n where hn: "n \<in> ?N" and t: "t = of_nat n" by blast
    have eq: "?r ^ 2 + 2 * ?r * Re B * t + (Re B ^ 2 + Im B ^ 2) * t ^ 2 =
      ?r ^ 2 + 2 * ?r * Re B' * t + (Re B' ^ 2 + Im B' ^ 2) * t ^ 2"
      using NR[OF hn] normone by (simp add: t)
    show "0 + (2 * ?r * (Re B - Re B')) * t +
      ((Re B ^ 2 + Im B ^ 2) - (Re B' ^ 2 + Im B' ^ 2)) * t ^ 2 = 0"
    proof -
      have "0 + (2 * ?r * (Re B - Re B')) * t +
          ((Re B ^ 2 + Im B ^ 2) - (Re B' ^ 2 + Im B' ^ 2)) * t ^ 2 =
        (?r ^ 2 + 2 * ?r * Re B * t + (Re B ^ 2 + Im B ^ 2) * t ^ 2) -
        (?r ^ 2 + 2 * ?r * Re B' * t + (Re B' ^ 2 + Im B' ^ 2) * t ^ 2)" by algebra
      also have "... = 0" using eq by simp
      finally show ?thesis .
    qed
  qed
  have coefficients: "0 = (0::real) \<and> 2 * ?r * (Re B - Re B') = 0 \<and>
    (Re B ^ 2 + Im B ^ 2) - (Re B' ^ 2 + Im B' ^ 2) = 0"
    by (rule quadratic_eq_zero_of_three_zeros[OF finR _ Q]) (simp add: cardR)
  have re: "Re B' = Re B" using coefficients rnz by auto
  have imsq: "Im B' ^ 2 = Im B ^ 2" using coefficients re by simp
  have imcases: "Im B' = Im B \<or> Im B' = - Im B" using imsq by (simp only: power2_eq_iff)
  have conjcoeff: "\<forall>n. coeff S n * beta ^ n = cnj (coeff S n)"
  proof (cases "Im B' = Im B")
    case True
    have BB: "B' = B" using re True by (simp add: complex_eq_iff)
    have "beta = 1"
    proof (rule hrig)
      fix n
      assume hn: "n \<in> ?N"
      have nz: "of_real ?r + B * of_nat n \<noteq> 0"
        using SD[OF hn] Dnz[OF hn] hn by auto
      show "beta ^ n = 1" using rel[OF hn] BB nz by simp
    qed
    with hb1 show ?thesis by simp
  next
    case False
    have BB: "B' = cnj B" using re imcases False by (simp add: complex_eq_iff)
    show ?thesis
    proof
      fix n
      show "coeff S n * beta ^ n = cnj (coeff S n)"
      proof (cases "n \<in> ?N")
        case True
        have eq: "(coeff S n * beta ^ n) * ?D n = cnj (coeff S n) * ?D n"
        proof -
          have "(coeff S n * beta ^ n) * ?D n = beta ^ n * (coeff S n * ?D n)" by algebra
          also have "... = of_real ?r + B' * of_nat n" using SD[OF True] rel[OF True] by simp
          also have "... = cnj (of_real ?r + B * of_nat n)" by (simp add: BB)
          also have "... = cnj (coeff S n) * ?D n"
            by (simp only: SD[OF True, symmetric] complex_cnj_mult Dcnj)
          finally show ?thesis .
        qed
        show ?thesis using eq Dnz[OF True] by simp
      next
        case False
        then show ?thesis by simp
      qed
    qed
  qed
  show ?thesis using normone conjcoeff by simp
qed

section \<open>Two Root Normalization\<close>

lemma six_term_two_roots:
  fixes S :: "complex poly"
  assumes h6: "termCount S = 6" and h1: "coeff S 0 = 1"
    and hrig: "\<And>z :: complex. (\<And>n. n \<in> sparse_support S \<Longrightarrow> z ^ n = 1) \<Longrightarrow> z = 1"
    and ha: "alpha \<noteq> 0" and hab: "alpha \<noteq> beta"
    and ha4: "([:0,1:] - [:alpha:]) ^ 4 dvd S"
    and hb4: "([:0,1:] - [:beta:]) ^ 4 dvd S"
  shows "(\<forall>gamma :: complex. ([:0,1:] - [:gamma:]) ^ 4 dvd S \<longrightarrow>
      gamma = alpha \<or> gamma = beta) \<and>
    (\<exists>c :: complex. c \<noteq> 0 \<and>
      (\<forall>n. Im (coeff (pcompose S [:0,c:]) n) = 0) \<and>
      Im (alpha / c) \<noteq> 0 \<and> beta / c = cnj (alpha / c) \<and>
      norm (alpha / c) ^ 2 = 1)"
proof -
  let ?S1 = "pcompose S [:0,alpha:]"
  have supp: "sparse_support ?S1 = sparse_support S" by (rule support_comp_C_mul_X[OF ha])
  have h61: "termCount ?S1 = 6" using termCount_comp_C_mul_X[OF ha, of S] h6 by simp
  have h11: "coeff ?S1 0 = 1" by (simp add: coeff_comp_C_mul_X h1 poly_0_coeff_0)
  have rigid1: "\<And>z :: complex. (\<And>n. n \<in> sparse_support ?S1 \<Longrightarrow> z ^ n = 1) \<Longrightarrow> z = 1"
    using hrig supp by blast
  have hone: "([:0,1:] - [:1:]) ^ 4 dvd ?S1"
    using pow_dvd_comp_C_mul_X[OF ha, where a=alpha and m=4 and S=S] ha4 ha by simp
  have core: "\<And>gamma. ([:0,1:] - [:gamma:]) ^ 4 dvd S \<Longrightarrow> gamma \<noteq> alpha \<Longrightarrow>
      norm (gamma / alpha) ^ 2 = 1 \<and> (\<forall>n. coeff ?S1 n * (gamma / alpha) ^ n = cnj (coeff ?S1 n))"
  proof -
    fix gamma
    assume hg4: "([:0,1:] - [:gamma:]) ^ 4 dvd S" and hga: "gamma \<noteq> alpha"
    have d: "([:0,1:] - [:gamma / alpha:]) ^ 4 dvd ?S1"
      using pow_dvd_comp_C_mul_X[OF ha, where a=gamma and m=4 and S=S] hg4 by simp
    have ne: "gamma / alpha \<noteq> 1" using ha hga by simp
    show "norm (gamma / alpha) ^ 2 = 1 \<and> (\<forall>n. coeff ?S1 n * (gamma / alpha) ^ n = cnj (coeff ?S1 n))"
      by (rule normSq_eq_one_and_coeff_mul_pow_eq_conj[OF h61 h11 rigid1 hone d ne])
  qed
  have beta_core:
    "norm (beta / alpha) ^ 2 = 1 \<and> (\<forall>n. coeff ?S1 n * (beta / alpha) ^ n = cnj (coeff ?S1 n))"
    by (rule core[OF hb4]) (use hab in auto)
  have bn: "norm (beta / alpha) ^ 2 = 1" using beta_core by blast
  have bc: "\<And>n. coeff ?S1 n * (beta / alpha) ^ n = cnj (coeff ?S1 n)" using beta_core by blast
  have hb: "beta \<noteq> 0" using bn by auto
  have roots: "\<And>gamma. ([:0,1:] - [:gamma:]) ^ 4 dvd S \<Longrightarrow> gamma = alpha \<or> gamma = beta"
  proof -
    fix gamma
    assume hg4: "([:0,1:] - [:gamma:]) ^ 4 dvd S"
    show "gamma = alpha \<or> gamma = beta"
    proof (cases "gamma = alpha")
      case True
      then show ?thesis by simp
    next
      case False
      have gc: "\<And>n. coeff ?S1 n * (gamma / alpha) ^ n = cnj (coeff ?S1 n)"
        using core[OF hg4 False] by blast
      have ratio: "gamma / beta = 1"
      proof (rule hrig)
        fix n
        assume hn: "n \<in> sparse_support S"
        have coeffnz: "coeff ?S1 n \<noteq> 0" using hn supp by auto
        have eq: "coeff ?S1 n * (gamma / alpha) ^ n = coeff ?S1 n * (beta / alpha) ^ n"
          by (simp only: gc bc)
        have powers: "gamma ^ n = beta ^ n" using eq coeffnz ha by (simp add: power_divide)
        show "(gamma / beta) ^ n = 1" using hb powers by (simp add: power_divide)
      qed
      then have "gamma = beta" using hb by simp
      then show ?thesis by simp
    qed
  qed
  define eta where "eta = csqrt (beta / alpha)"
  have eta_square: "eta ^ 2 = beta / alpha" by (simp add: eta_def)
  have normratio: "norm (beta / alpha) = 1"
    by (rule power2_eq_imp_eq) (use bn in auto)
  have normeta: "norm eta ^ 2 = 1" by (simp add: normratio eta_def)
  have etanz: "eta \<noteq> 0" using hb ha by (simp add: eta_def)
  have etamul: "eta * cnj eta = 1" using complex_norm_square[of eta] normeta by simp
  have cnjeta: "cnj eta = inverse eta" using etamul etanz by (simp add: field_simps)
  have ac: "alpha / (alpha * eta) = cnj eta" using ha etanz by (simp add: cnjeta field_simps)
  have realcoeff: "\<And>n. Im (coeff (pcompose S [:0,alpha * eta:]) n) = 0"
  proof -
    fix n
    have hc: "coeff S n * alpha ^ n * (beta / alpha) ^ n = cnj (coeff S n * alpha ^ n)"
      using bc[of n] by (simp only: coeff_comp_C_mul_X)
    have "cnj (coeff (pcompose S [:0,alpha * eta:]) n) =
        cnj (coeff S n * alpha ^ n) * (cnj eta) ^ n"
      by (simp add: coeff_comp_C_mul_X power_mult_distrib mult.assoc)
    also have "... = coeff S n * alpha ^ n * (beta / alpha) ^ n * (inverse eta) ^ n"
      by (simp only: hc[symmetric] cnjeta)
    also have "... = coeff S n * (alpha * eta) ^ n"
    proof -
      have sq: "(beta / alpha) ^ n = eta ^ n * eta ^ n"
        by (subst eta_square[symmetric]) (simp only: power2_eq_square power_mult_distrib)
      have "coeff S n * alpha ^ n * (beta / alpha) ^ n * (inverse eta) ^ n =
          (coeff S n * alpha ^ n) * ((eta ^ n * eta ^ n) * inverse (eta ^ n))"
        by (simp only: sq power_inverse mult.assoc)
      also have "... = (coeff S n * alpha ^ n) * eta ^ n"
        using etanz by (simp add: mult.assoc)
      also have "... = coeff S n * (alpha * eta) ^ n"
        by (simp only: power_mult_distrib mult.assoc)
      finally show ?thesis .
    qed
    also have "... = coeff (pcompose S [:0,alpha * eta:]) n"
      by (simp only: coeff_comp_C_mul_X)
    finally show "Im (coeff (pcompose S [:0,alpha * eta:]) n) = 0"
      by (simp only: cnj_eq_self_iff_Im_zero)
  qed
  have nonreal: "Im (alpha / (alpha * eta)) \<noteq> 0"
  proof
    assume "Im (alpha / (alpha * eta)) = 0"
    then have im: "Im eta = 0" by (simp add: ac)
    have re: "Re eta ^ 2 = 1" using normeta by (simp add: norm_sq_Re_Im im)
    have "eta ^ 2 = 1" by (simp add: complex_eq_iff Re_power2 Im_power2 im re)
    then have "beta / alpha = 1" using eta_square by simp
    then have "beta = alpha" using ha by simp
    with hab show False by simp
  qed
  have conjugates: "beta / (alpha * eta) = cnj (alpha / (alpha * eta))"
  proof -
    have "beta / (alpha * eta) = (beta / alpha) / eta" by simp
    also have "... = eta" by (simp only: eta_square[symmetric]) (simp add: power2_eq_square etanz)
    also have "... = cnj (alpha / (alpha * eta))" by (simp add: ac)
    finally show ?thesis .
  qed
  have normalized: "norm (alpha / (alpha * eta)) ^ 2 = 1"
    by (simp add: ac normeta)
  show ?thesis
  proof (rule conjI)
    show "\<forall>gamma :: complex. ([:0,1:] - [:gamma:]) ^ 4 dvd S \<longrightarrow> gamma = alpha \<or> gamma = beta"
      using roots by blast
    show "\<exists>c :: complex. c \<noteq> 0 \<and> (\<forall>n. Im (coeff (pcompose S [:0,c:]) n) = 0) \<and>
      Im (alpha / c) \<noteq> 0 \<and> beta / c = cnj (alpha / c) \<and> norm (alpha / c) ^ 2 = 1"
      by (rule exI[of _ "alpha * eta"])
         (use ha etanz realcoeff nonreal conjugates normalized in auto)
  qed
qed

end
