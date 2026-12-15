theory Poisson_Bracket_Structure
  imports Bivariate_Weighted_Symbols "HOL-Analysis.Convex" Weyl_Symbol_Contractions
begin

no_notation
  elt_set_plus (infixl \<open>+o\<close> 70) and
  elt_set_times (infixl \<open>*o\<close> 80) and
  elt_set_eq (infix \<open>=o\<close> 50)

text \<open>Bivariate Poisson bracket algebra, endpoint maximizers, homogeneous endpoints,
convex hulls, diagonal start, and Euler-bracket identities.\<close>

section \<open>Poisson Power Cancellation\<close>

lemma derivative_finite_sum:
 "pderiv(sum f S)=sum (\<lambda>x. pderiv(f x)) S"
 using higher_pderiv_sum[where n=1 and f=f and A=S] by simp
lemma biv_dx_mult:
 "biv_dx(p*q)=biv_dx p*q+p*biv_dx q"
 by (rule poly_eqI; simp only: biv_dx_def coeff_map_poly pderiv_0 coeff_add coeff_mult
     derivative_finite_sum pderiv_mult sum.distrib)
    (simp add: algebra_simps)
lemma biv_dy_mult:
 "biv_dy(p*q)=biv_dy p*q+p*biv_dy q"
 by (simp add: biv_dy_def pderiv_mult algebra_simps)
lemma biv_dx_one [simp]: "biv_dx 1=0"
 by (simp add: biv_dx_def one_pCons map_poly_pCons)
lemma biv_dy_one [simp]: "biv_dy 1=0"
 by (simp add: biv_dy_def)
lemma biv_dx_power_Suc:
 "biv_dx(p^Suc n)=of_nat(Suc n)*p^n*biv_dx p"
 by (induction n) (simp_all add: biv_dx_mult algebra_simps)
lemma biv_dy_power_Suc:
 "biv_dy(p^Suc n)=of_nat(Suc n)*p^n*biv_dy p"
 by (induction n) (simp_all add: biv_dy_mult algebra_simps)
lemma biv_dx_power:
 "biv_dx(p^n)=of_nat n*p^(n-1)*biv_dx p"
 by (cases n) (simp_all add: biv_dx_power_Suc del: power_Suc)
lemma biv_dy_power:
 "biv_dy(p^n)=of_nat n*p^(n-1)*biv_dy p"
 by (cases n) (simp_all add: biv_dy_power_Suc del: power_Suc)
lemma biv_dx_const [simp]: "biv_dx [:[:c:]:]=0"
 by (simp add: biv_dx_def map_poly_pCons)
lemma biv_dy_const [simp]: "biv_dy [:[:c:]:]=0"
 by (simp add: biv_dy_def)
lemma biv_poisson_const_left:
 "biv_poisson ([:[:c:]:]*R) F=[:[:c:]:]*biv_poisson R F"
 by (simp only: biv_poisson_def biv_dx_mult biv_dy_mult biv_dx_const biv_dy_const)
    (simp add: algebra_simps)
lemma biv_poisson_const_right:
 "biv_poisson R ([:[:c:]:]*F)=[:[:c:]:]*biv_poisson R F"
 by (simp only: biv_poisson_def biv_dx_mult biv_dy_mult biv_dx_const biv_dy_const)
    (simp add: algebra_simps)
lemma poisson_power_left:
 fixes R F :: "complex bivariate"
 shows "biv_poisson(R^k)F=of_nat k*R^(k-1)*biv_poisson R F"
 by (simp only: biv_poisson_def biv_dx_power biv_dy_power) (simp add: algebra_simps)
lemma poisson_power_companion_cancel:
 fixes R F :: "complex bivariate" and mu :: complex
 assumes mu: "mu\<noteq>0" and k: "0<k" and R: "R\<noteq>0"
 and h: "biv_poisson ([:[:mu:]:]*R^k) F=[:[:mu:]:]*R^k"
 shows "biv_poisson R ([:[:of_nat k:]:]*F)=R"
proof -
 have power: "R^k=R^(k-1)*R"
 proof -
  have eq: "Suc(k-1)=k" using k by arith
  show ?thesis using power_Suc2[of R "k-1"] by (simp only: eq)
 qed
 have expanded: "[:[:mu:]:]*(of_nat k*R^(k-1)*biv_poisson R F)=[:[:mu:]:]*R^k"
  using h by (simp only: biv_poisson_const_left poisson_power_left)
 have factor: "([:[:mu:]:]*R^(k-1))*(of_nat k*biv_poisson R F)=([:[:mu:]:]*R^(k-1))*R"
  using expanded by (simp only: power) (simp add: algebra_simps)
 have nz: "[:[:mu:]:]*R^(k-1)\<noteq>0" using mu R by simp
 have cancel: "of_nat k*biv_poisson R F=R" using factor by (simp only: mult_left_cancel[OF nz])
 show ?thesis unfolding biv_poisson_const_right using cancel by (simp only: of_nat_poly)
qed

lemma zeroth_power_bracket_control:
 "biv_poisson ((R::complex bivariate)^0) F=0"
 by (simp add: biv_poisson_def)
lemma first_power_bracket_control:
 "biv_poisson ((R::complex bivariate)^1) F=biv_poisson R F"
 by simp
lemma poisson_sign_control:
 "biv_poisson (biv_monom (1::complex) 0 1) (biv_monom 1 1 0)=biv_monom 1 0 0"
 by (simp add: biv_poisson_def biv_dx_monom biv_dy_monom biv_mult_monom numeral_eq_Suc)

section \<open>Poisson Endpoint Maximizers\<close>

text \<open>Endpoint maximizers for the bivariate Poisson bracket under arbitrary signed
auxiliary weights.\<close>

lemma endpoint_biv_monom_diff:
  "biv_monom a i j-biv_monom b i j=biv_monom (a-b) i j"
  for a b :: "complex"
  by (rule biv_eqI) simp
lemma endpoint_biv_monom_neg:
  "-biv_monom a i j=biv_monom (-a) i j" for a :: complex
  by (rule biv_eqI) (simp add: biv_coeff_def biv_monom_def coeff_monom)
lemma endpoint_biv_smult_monom:
  "smult [:c:] (biv_monom a i j)=biv_monom (c*a) i j" for a c :: complex
  by (rule biv_eqI) simp

lemma poisson_monomial_formula:
  fixes a b :: complex
  shows "biv_poisson (biv_monom a i j) (biv_monom b k l)=
    smult [:of_nat j*of_nat k-of_nat i*of_nat l:]
      (biv_monom (a*b) (i+k-1) (j+l-1))"
  by (cases i; cases j; cases k; cases l)
    (simp_all add: biv_poisson_def biv_dx_monom biv_dy_monom biv_mult_monom
      endpoint_biv_monom_diff endpoint_biv_monom_neg endpoint_biv_smult_monom
      algebra_simps)

lemma poisson_monomial_general:
  fixes a b :: complex and d e :: "nat\<times>nat"
  shows "biv_poisson (biv_monom a (fst d) (snd d)) (biv_monom b (fst e) (snd e))=
    smult [:of_nat(snd d)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e):]
      (biv_monom (a*b) (fst d+fst e-1) (snd d+snd e-1))"
  by (rule poisson_monomial_formula)

lemma endpoint_unique_top_component:
  fixes p :: "complex bivariate"
  assumes d: "d\<in>biv_support p"
    and unique: "\<And>x. x\<in>biv_support p \<Longrightarrow>
      pair_weight rho sigma x=pair_weight rho sigma d \<Longrightarrow> x=d"
  shows "weighted_component rho sigma (pair_weight rho sigma d) p=
    biv_monom (biv_coeff p (fst d) (snd d)) (fst d) (snd d)"
proof (rule biv_eqI)
  fix i j
  show "biv_coeff (weighted_component rho sigma (pair_weight rho sigma d) p) i j=
    biv_coeff (biv_monom (biv_coeff p (fst d) (snd d)) (fst d) (snd d)) i j"
  proof (cases "(i,j)=d")
    case True
    then show ?thesis by (cases d) (simp add: weighted_component_coeff)
  next
    case False
    have zero: "pair_weight rho sigma (i,j)=pair_weight rho sigma d \<Longrightarrow>
      biv_coeff p i j=0"
    proof -
      assume weight: "pair_weight rho sigma (i,j)=pair_weight rho sigma d"
      show "biv_coeff p i j=0"
      proof (rule ccontr)
        assume "biv_coeff p i j\<noteq>0"
        then have "(i,j)\<in>biv_support p" by (simp add: biv_support_def)
        from unique[OF this weight] False show False by contradiction
      qed
    qed
    have coords: "\<not>(i=fst d \<and> j=snd d)" using False by (cases d) auto
    show ?thesis using zero coords by (simp add: weighted_component_coeff)
  qed
qed

lemma poisson_unique_maximizers_collinear_of_top_zero:
  fixes p q :: "complex bivariate" and rho sigma :: int
  assumes top_zero: "weighted_component rho sigma
      (pair_weight rho sigma d+pair_weight rho sigma e-(rho+sigma)) (biv_poisson p q)=0"
    and d: "d\<in>biv_support p" and e: "e\<in>biv_support q"
    and dmax: "\<And>x. x\<in>biv_support p \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma d"
    and emax: "\<And>x. x\<in>biv_support q \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma e"
    and dunique: "\<And>x. x\<in>biv_support p \<Longrightarrow>
      pair_weight rho sigma x=pair_weight rho sigma d \<Longrightarrow> x=d"
    and eunique: "\<And>x. x\<in>biv_support q \<Longrightarrow>
      pair_weight rho sigma x=pair_weight rho sigma e \<Longrightarrow> x=e"
  shows "(of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e)=0"
proof -
  have pc: "weighted_component rho sigma (pair_weight rho sigma d) p=
    biv_monom (biv_coeff p (fst d) (snd d)) (fst d) (snd d)"
    by (rule endpoint_unique_top_component[OF d dunique])
  have qc: "weighted_component rho sigma (pair_weight rho sigma e) q=
    biv_monom (biv_coeff q (fst e) (snd e)) (fst e) (snd e)"
    by (rule endpoint_unique_top_component[OF e eunique])
  have mono_zero: "biv_poisson
    (biv_monom (biv_coeff p (fst d) (snd d)) (fst d) (snd d))
    (biv_monom (biv_coeff q (fst e) (snd e)) (fst e) (snd e))=0"
    using poisson_weighted_component_of_bounds[OF dmax emax, where p=p and q=q] top_zero
    by (simp only: pc qc)
  have product_zero: "((of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e))*
    (biv_coeff p (fst d) (snd d)*biv_coeff q (fst e) (snd e))=0"
    using mono_zero by (simp add: poisson_monomial_general endpoint_biv_smult_monom)
  have p_nonzero: "biv_coeff p (fst d) (snd d)\<noteq>0"
    using d by (simp add: biv_support_def)
  have q_nonzero: "biv_coeff q (fst e) (snd e)\<noteq>0"
    using e by (simp add: biv_support_def)
  show ?thesis using product_zero p_nonzero q_nonzero by simp
qed

lemma poisson_unique_maximizers_collinear:
  fixes p q :: "complex bivariate" and rho sigma :: int
  assumes bracket: "biv_poisson p q=0"
    and d: "d\<in>biv_support p" and e: "e\<in>biv_support q"
    and dmax: "\<And>x. x\<in>biv_support p \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma d"
    and emax: "\<And>x. x\<in>biv_support q \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma e"
    and dunique: "\<And>x. x\<in>biv_support p \<Longrightarrow>
      pair_weight rho sigma x=pair_weight rho sigma d \<Longrightarrow> x=d"
    and eunique: "\<And>x. x\<in>biv_support q \<Longrightarrow>
      pair_weight rho sigma x=pair_weight rho sigma e \<Longrightarrow> x=e"
  shows "(of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e)=0"
  by (rule poisson_unique_maximizers_collinear_of_top_zero[OF _ d e dmax emax dunique eunique])
    (simp add: bracket)

section \<open>Poisson Fixed Point Division\<close>

lemma poisson_mul_right:
  fixes f g h :: "complex bivariate"
  shows "biv_poisson f (g*h) = biv_poisson f g * h + g * biv_poisson f h"
  by (simp only: biv_poisson_def biv_dx_mult biv_dy_mult)
    (simp add: algebra_simps)

lemma poisson_self:
  fixes f :: "complex bivariate"
  shows "biv_poisson f f = 0"
  by (simp add: biv_poisson_def mult.commute)

lemma poisson_fixed_point_of_division:
  fixes f g h F :: "complex bivariate"
  assumes "h\<noteq>0" "biv_poisson f g = h"
    "biv_poisson f h = 0" "h*F=f*g"
  shows "biv_poisson f F = f"
proof -
  have left: "biv_poisson f (h*F)=h*biv_poisson f F"
    by (simp only: poisson_mul_right assms(3)) simp
  have right: "biv_poisson f (f*g)=f*h"
    by (simp only: poisson_mul_right poisson_self assms(2)) simp
  have equal: "h*biv_poisson f F=h*f"
    using left right assms(4) by (metis mult.commute)
  show ?thesis using equal assms(1) by simp
qed

section \<open>Poisson Homogeneous Endpoints\<close>

definition perp_weight :: "int \<Rightarrow> int \<Rightarrow> int\<times>int" where
  "perp_weight rho sigma=(sigma,-rho)"

lemma exponent_eq_of_weights_eq_of_perp_eq:
  fixes rho sigma :: int and d e :: "nat\<times>nat"
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and original: "pair_weight rho sigma d=pair_weight rho sigma e"
    and perpendicular: "pair_weight sigma (-rho) d=pair_weight sigma (-rho) e"
  shows "d=e"
proof -
  let ?dx = "int(fst d)-int(fst e)"
  let ?dy = "int(snd d)-int(snd e)"
  have first: "rho*?dx+sigma*?dy=0"
    using original by (simp add: pair_weight_def algebra_simps)
  have second: "sigma*?dx-rho*?dy=0"
    using perpendicular by (simp add: pair_weight_def algebra_simps)
  have dx: "(rho*rho+sigma*sigma)*?dx=0"
  proof -
    have "(rho*rho+sigma*sigma)*?dx=rho*(rho*?dx+sigma*?dy)+sigma*(sigma*?dx-rho*?dy)"
      by (simp add: algebra_simps)
    then show ?thesis using first second by simp
  qed
  have dy: "(rho*rho+sigma*sigma)*?dy=0"
  proof -
    have "(rho*rho+sigma*sigma)*?dy=sigma*(rho*?dx+sigma*?dy)-rho*(sigma*?dx-rho*?dy)"
      by (simp add: algebra_simps)
    then show ?thesis using first second by simp
  qed
  have square_nonzero: "rho*rho+sigma*sigma\<noteq>0"
    using nonzero by (simp add: sum_squares_eq_zero_iff)
  have fst_eq: "fst d=fst e" using dx square_nonzero by auto
  have snd_eq: "snd d=snd e" using dy square_nonzero by auto
  show ?thesis using fst_eq snd_eq by (simp add: prod_eq_iff)
qed

lemma endpoint_pair_weight_neg:
  "pair_weight (-rho) (-sigma) u=-pair_weight rho sigma u"
  by (simp add: pair_weight_def algebra_simps)

lemma endpoint_of_homogeneous_support:
  fixes p :: "complex bivariate" and rho sigma aux_rho aux_sigma degree :: int
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and auxiliary: "(aux_rho,aux_sigma)=(sigma,-rho) \<or> (aux_rho,aux_sigma)=(-sigma,rho)"
    and homogeneous: "\<And>u. u\<in>biv_support p \<Longrightarrow> pair_weight rho sigma u=degree"
    and p_nonzero: "p\<noteq>0"
  shows "\<exists>d\<in>biv_support p.
    (\<forall>x\<in>biv_support p. pair_weight aux_rho aux_sigma x\<le>pair_weight aux_rho aux_sigma d) \<and>
    (\<forall>x\<in>biv_support p. pair_weight aux_rho aux_sigma x=pair_weight aux_rho aux_sigma d \<longrightarrow> x=d)"
proof -
  have support_nonempty: "biv_support p\<noteq>{}" using p_nonzero by simp
  have maximum_member: "Max (pair_weight aux_rho aux_sigma ` biv_support p)\<in>
    pair_weight aux_rho aux_sigma ` biv_support p"
    by (rule Max_in) (use support_nonempty in auto)
  obtain d where d: "d\<in>biv_support p"
    and maximum:
      "Max (pair_weight aux_rho aux_sigma ` biv_support p)=pair_weight aux_rho aux_sigma d"
    using maximum_member by auto
  have bound: "pair_weight aux_rho aux_sigma x\<le>pair_weight aux_rho aux_sigma d"
    if x: "x\<in>biv_support p" for x
    unfolding maximum[symmetric] by (rule Max_ge) (use x in auto)
  have unique: "x=d" if x: "x\<in>biv_support p"
    and equal: "pair_weight aux_rho aux_sigma x=pair_weight aux_rho aux_sigma d" for x
  proof (rule exponent_eq_of_weights_eq_of_perp_eq[OF nonzero])
    show "pair_weight rho sigma x=pair_weight rho sigma d"
      using homogeneous[OF x] homogeneous[OF d] by simp
    show "pair_weight sigma (-rho) x=pair_weight sigma (-rho) d"
      using auxiliary equal by (auto simp: prod_eq_iff pair_weight_def algebra_simps)
  qed
  show ?thesis using d bound unique by blast
qed

lemma poisson_homogeneous_support_endpoints_collinear:
  fixes rho sigma degreeP degreeQ :: int and p q :: "complex bivariate"
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and p_homogeneous: "\<And>d. d\<in>biv_support p \<Longrightarrow> pair_weight rho sigma d=degreeP"
    and q_homogeneous: "\<And>e. e\<in>biv_support q \<Longrightarrow> pair_weight rho sigma e=degreeQ"
    and p_nonzero: "p\<noteq>0" and q_nonzero: "q\<noteq>0"
    and bracket: "biv_poisson p q=0"
  shows "\<exists>dp dm ep em.
    dp\<in>biv_support p \<and> dm\<in>biv_support p \<and>
    ep\<in>biv_support q \<and> em\<in>biv_support q \<and>
    (\<forall>x\<in>biv_support p. pair_weight sigma (-rho) x\<le>pair_weight sigma (-rho) dp) \<and>
    (\<forall>x\<in>biv_support p. pair_weight sigma (-rho) dm\<le>pair_weight sigma (-rho) x) \<and>
    (\<forall>x\<in>biv_support q. pair_weight sigma (-rho) x\<le>pair_weight sigma (-rho) ep) \<and>
    (\<forall>x\<in>biv_support q. pair_weight sigma (-rho) em\<le>pair_weight sigma (-rho) x) \<and>
    (of_nat(snd dp)::complex)*of_nat(fst ep)-of_nat(fst dp)*of_nat(snd ep)=0 \<and>
    (of_nat(snd dm)::complex)*of_nat(fst em)-of_nat(fst dm)*of_nat(snd em)=0"
proof -
  obtain dp where dp: "dp\<in>biv_support p"
    and dpmax: "\<And>x. x\<in>biv_support p \<Longrightarrow> pair_weight sigma (-rho) x\<le>pair_weight sigma (-rho) dp"
    and dpuniq: "\<And>x. x\<in>biv_support p \<Longrightarrow>
      pair_weight sigma (-rho) x=pair_weight sigma (-rho) dp \<Longrightarrow> x=dp"
    using endpoint_of_homogeneous_support[OF nonzero _ p_homogeneous p_nonzero,
      where aux_rho=sigma and aux_sigma="-rho"] by blast
  obtain ep where ep: "ep\<in>biv_support q"
    and epmax: "\<And>x. x\<in>biv_support q \<Longrightarrow> pair_weight sigma (-rho) x\<le>pair_weight sigma (-rho) ep"
    and epuniq: "\<And>x. x\<in>biv_support q \<Longrightarrow>
      pair_weight sigma (-rho) x=pair_weight sigma (-rho) ep \<Longrightarrow> x=ep"
    using endpoint_of_homogeneous_support[OF nonzero _ q_homogeneous q_nonzero,
      where aux_rho=sigma and aux_sigma="-rho"] by blast
  obtain dm where dm: "dm\<in>biv_support p"
    and dmmax: "\<And>x. x\<in>biv_support p \<Longrightarrow> pair_weight (-sigma) rho x\<le>pair_weight (-sigma) rho dm"
    and dmuniq: "\<And>x. x\<in>biv_support p \<Longrightarrow>
      pair_weight (-sigma) rho x=pair_weight (-sigma) rho dm \<Longrightarrow> x=dm"
    using endpoint_of_homogeneous_support[OF nonzero _ p_homogeneous p_nonzero,
      where aux_rho="-sigma" and aux_sigma=rho] by blast
  obtain em where em: "em\<in>biv_support q"
    and emmax: "\<And>x. x\<in>biv_support q \<Longrightarrow> pair_weight (-sigma) rho x\<le>pair_weight (-sigma) rho em"
    and emuniq: "\<And>x. x\<in>biv_support q \<Longrightarrow>
      pair_weight (-sigma) rho x=pair_weight (-sigma) rho em \<Longrightarrow> x=em"
    using endpoint_of_homogeneous_support[OF nonzero _ q_homogeneous q_nonzero,
      where aux_rho="-sigma" and aux_sigma=rho] by blast
  have plus: "(of_nat(snd dp)::complex)*of_nat(fst ep)-of_nat(fst dp)*of_nat(snd ep)=0"
    by (rule poisson_unique_maximizers_collinear[OF bracket dp ep dpmax epmax dpuniq epuniq])
  have minus: "(of_nat(snd dm)::complex)*of_nat(fst em)-of_nat(fst dm)*of_nat(snd em)=0"
    by (rule poisson_unique_maximizers_collinear[OF bracket dm em dmmax emmax dmuniq emuniq])
  have neg_weight: "pair_weight (-sigma) rho x=-pair_weight sigma (-rho) x" for x
    by (simp add: pair_weight_def algebra_simps)
  have dmmin: "\<forall>x\<in>biv_support p. pair_weight sigma (-rho) dm\<le>pair_weight sigma (-rho) x"
    using dmmax by (simp add: neg_weight)
  have emmin: "\<forall>x\<in>biv_support q. pair_weight sigma (-rho) em\<le>pair_weight sigma (-rho) x"
    using emmax by (simp add: neg_weight)
  show ?thesis using dp dm ep em dpmax dmmin epmax emmin plus minus by blast
qed

section \<open>Poisson Endpoint Hulls\<close>

text \<open>Real-valued exponent points and convex endpoint hulls for bivariate Newton
supports.\<close>

definition exponent_point :: "nat\<times>nat \<Rightarrow> real\<times>real" where
  "exponent_point u=(of_nat(fst u),of_nat(snd u))"
definition real_weight :: "int \<Rightarrow> int \<Rightarrow> nat\<times>nat \<Rightarrow> real" where
  "real_weight rho sigma u= of_int rho* of_nat(fst u)+ of_int sigma* of_nat(snd u)"
definition real_perp_weight :: "int \<Rightarrow> int \<Rightarrow> nat\<times>nat \<Rightarrow> real" where
  "real_perp_weight rho sigma u= of_int sigma* of_nat(fst u)- of_int rho* of_nat(snd u)"
definition point_weight :: "int \<Rightarrow> int \<Rightarrow> real\<times>real \<Rightarrow> real" where
  "point_weight rho sigma z= of_int rho*fst z+ of_int sigma*snd z"
definition point_perp_weight :: "int \<Rightarrow> int \<Rightarrow> real\<times>real \<Rightarrow> real" where
  "point_perp_weight rho sigma z= of_int sigma*fst z- of_int rho*snd z"

lemma real_weight_eq_cast:
  "real_weight rho sigma u= of_int(pair_weight rho sigma u)"
  by (simp add: real_weight_def pair_weight_def algebra_simps)
lemma real_perp_weight_eq_cast:
  "real_perp_weight rho sigma u= of_int(pair_weight sigma (-rho) u)"
  by (simp add: real_perp_weight_def pair_weight_def algebra_simps)
lemma point_weight_exponent_point [simp]:
  "point_weight rho sigma (exponent_point u)=real_weight rho sigma u"
  by (simp add: point_weight_def exponent_point_def real_weight_def)
lemma point_perp_weight_exponent_point [simp]:
  "point_perp_weight rho sigma (exponent_point u)=real_perp_weight rho sigma u"
  by (simp add: point_perp_weight_def exponent_point_def real_perp_weight_def)
lemma point_weight_linear_combination:
  "point_weight rho sigma (a *\<^sub>R z+b *\<^sub>R z')=
    a*point_weight rho sigma z+b*point_weight rho sigma z'"
  by (simp add: point_weight_def algebra_simps)
lemma point_perp_weight_linear_combination:
  "point_perp_weight rho sigma (a *\<^sub>R z+b *\<^sub>R z')=
    a*point_perp_weight rho sigma z+b*point_perp_weight rho sigma z'"
  by (simp add: point_perp_weight_def algebra_simps)

lemma endpoint_point_eq_of_weights_eq_of_perp_eq:
  fixes rho sigma :: int and z z' :: "real\<times>real"
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and original: "point_weight rho sigma z=point_weight rho sigma z'"
    and perpendicular: "point_perp_weight rho sigma z=point_perp_weight rho sigma z'"
  shows "z=z'"
proof -
  let ?a = "of_int rho::real"
  let ?b = "of_int sigma::real"
  let ?dx = "fst z-fst z'"
  let ?dy = "snd z-snd z'"
  have first: "?a*?dx+?b*?dy=0"
    using original by (simp add: point_weight_def algebra_simps; linarith)
  have second: "?b*?dx-?a*?dy=0"
    using perpendicular by (simp add: point_perp_weight_def algebra_simps; linarith)
  have dx: "(?a*?a+?b*?b)*?dx=0"
  proof -
    have "(?a*?a+?b*?b)*?dx=?a*(?a*?dx+?b*?dy)+?b*(?b*?dx-?a*?dy)"
      by (simp add: algebra_simps)
    then show ?thesis using first second by simp
  qed
  have dy: "(?a*?a+?b*?b)*?dy=0"
  proof -
    have "(?a*?a+?b*?b)*?dy=?b*(?a*?dx+?b*?dy)-?a*(?b*?dx-?a*?dy)"
      by (simp add: algebra_simps)
    then show ?thesis using first second by simp
  qed
  have square_nonzero: "?a*?a+?b*?b\<noteq>0"
    using nonzero by (simp add: sum_squares_eq_zero_iff)
  have fst_eq: "fst z=fst z'" using dx square_nonzero by auto
  have snd_eq: "snd z=snd z'" using dy square_nonzero by auto
  show ?thesis using fst_eq snd_eq by (simp add: prod_eq_iff)
qed

lemma homogeneous_support_exponent_mem_endpoint_hull:
  fixes rho sigma degree :: int and p :: "complex bivariate"
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and homogeneous: "\<And>u. u\<in>biv_support p \<Longrightarrow> pair_weight rho sigma u=degree"
    and high: "dhi\<in>biv_support p" and low: "dlo\<in>biv_support p"
    and maximum: "\<And>u. u\<in>biv_support p \<Longrightarrow>
      pair_weight sigma (-rho) u\<le>pair_weight sigma (-rho) dhi"
    and minimum: "\<And>u. u\<in>biv_support p \<Longrightarrow>
      pair_weight sigma (-rho) dlo\<le>pair_weight sigma (-rho) u"
    and x: "x\<in>biv_support p"
  shows "exponent_point x\<in>convex hull {exponent_point dhi,exponent_point dlo}"
proof -
  have original_weight: "real_weight rho sigma u= of_int degree"
    if "u\<in>biv_support p" for u
    using homogeneous[OF that] by (simp add: real_weight_eq_cast)
  have upper: "real_perp_weight rho sigma x\<le>real_perp_weight rho sigma dhi"
    using maximum[OF x] by (simp add: real_perp_weight_eq_cast)
  have lower: "real_perp_weight rho sigma dlo\<le>real_perp_weight rho sigma x"
    using minimum[OF x] by (simp add: real_perp_weight_eq_cast)
  have ordered: "real_perp_weight rho sigma dlo\<le>real_perp_weight rho sigma dhi"
    using maximum[OF low] by (simp add: real_perp_weight_eq_cast)
  show ?thesis
  proof (cases "real_perp_weight rho sigma dhi=real_perp_weight rho sigma dlo")
    case True
    have real_equal: "real_perp_weight rho sigma x=real_perp_weight rho sigma dhi"
      using upper lower True by arith
    have perp_equal: "pair_weight sigma (-rho) x=pair_weight sigma (-rho) dhi"
      using real_equal by (simp add: real_perp_weight_eq_cast)
    have original_equal: "pair_weight rho sigma x=pair_weight rho sigma dhi"
      using homogeneous[OF x] homogeneous[OF high] by simp
    have equal: "x=dhi"
      by (rule exponent_eq_of_weights_eq_of_perp_eq[OF nonzero original_equal perp_equal])
    have "exponent_point dhi\<in>convex hull {exponent_point dhi,exponent_point dlo}"
      by (rule hull_inc) simp
    then show ?thesis using equal by simp
  next
    case False
    let ?H = "real_perp_weight rho sigma dhi"
    let ?L = "real_perp_weight rho sigma dlo"
    let ?X = "real_perp_weight rho sigma x"
    let ?t = "(?X-?L)/(?H-?L)"
    let ?z = "?t *\<^sub>R exponent_point dhi+(1-?t) *\<^sub>R exponent_point dlo"
    have strict: "?L<?H" using ordered False by arith
    have denominator: "0<?H-?L" using strict by arith
    have denominator_nonzero: "?H-?L\<noteq>0" using denominator by arith
    have t_nonnegative: "0\<le>?t"
      by (rule divide_nonneg_pos) (use lower denominator in auto)
    have t_le_one: "?t\<le>1"
      using upper denominator by (simp add: divide_le_eq)
    have denominator_times_t: "(?H-?L)*?t=?X-?L"
      using denominator_nonzero by simp
    have interpolation: "?X=?t*?H+(1-?t)*?L"
      using denominator_times_t by algebra
    have z_original: "point_weight rho sigma ?z= of_int degree"
      by (simp only: point_weight_linear_combination point_weight_exponent_point
        original_weight[OF high] original_weight[OF low]) (simp add: algebra_simps)
    have z_perpendicular: "point_perp_weight rho sigma ?z=?X"
      using interpolation
        by (simp only: point_perp_weight_linear_combination point_perp_weight_exponent_point)
    have points_equal: "exponent_point x=?z"
    proof (rule endpoint_point_eq_of_weights_eq_of_perp_eq[OF nonzero])
      show "point_weight rho sigma (exponent_point x)=point_weight rho sigma ?z"
        using original_weight[OF x] z_original by simp
      show "point_perp_weight rho sigma (exponent_point x)=point_perp_weight rho sigma ?z"
        using z_perpendicular by simp
    qed
    have z_in_hull: "?z\<in>convex hull {exponent_point dhi,exponent_point dlo}"
      unfolding convex_hull_2
      by (rule CollectI, rule exI[of _ ?t], rule exI[of _ "1-?t"])
        (use t_nonnegative t_le_one in auto)
    show ?thesis using points_equal z_in_hull by simp
  qed
qed

section \<open>Poisson Diagonal Start\<close>

lemma exponent_eq_of_grade_and_weight:
 fixes rho sigma::int and d e::"nat\<times>nat"
 assumes sum: "rho+sigma\<noteq>0" and grade: "pair_grade d=pair_grade e"
 and weight: "pair_weight rho sigma d=pair_weight rho sigma e"
 shows "d=e"
proof -
 have g: "int(fst d)-int(snd d)=int(fst e)-int(snd e)" using grade by (simp add: pair_grade_def)
 have w: "rho*int(fst d)+sigma*int(snd d)=rho*int(fst e)+sigma*int(snd e)"
   using weight by (simp add: pair_weight_def mult.commute)
 have product: "(int(fst d)-int(fst e))*(rho+sigma)=0"
 proof -
   have scaled: "sigma*(int(fst d)-int(snd d))=sigma*(int(fst e)-int(snd e))"
     using arg_cong[OF g, of "\<lambda>z. sigma*z"] .
   show ?thesis using scaled w by (simp add: algebra_simps; linarith)
 qed
 have fx: "fst d=fst e" using product sum by auto
 have sy: "snd d=snd e" using fx g by auto
 show ?thesis using fx sy by (simp add: prod_eq_iff)
qed

lemma corner_diagonal_weight_eq_grade:
 "pair_weight 1 (-1) d=pair_grade d"
 by (simp add: pair_weight_def pair_grade_def)

lemma poisson_support_weight_le:
 fixes R F::"complex bivariate"
 assumes R: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x\<le>m"
 and F: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_weight rho sigma x\<le>n"
 and e: "e\<in>biv_support(biv_poisson R F)"
 shows "pair_weight rho sigma e\<le>m+n-(rho+sigma)"
 by (rule poisson_support_bound[OF R F e])

lemma poisson_companion_top_grade_nonnegative:
 fixes R F::"complex bivariate"
 assumes companion: "biv_poisson R F=R" and d: "d\<in>biv_support R"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x\<le>pair_grade d"
 and emax: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x\<le>pair_grade e"
 shows "0\<le>pair_grade e"
proof -
 have db: "d\<in>biv_support(biv_poisson R F)" using d companion by simp
 have Rb: "pair_weight 1 (-1) x\<le>pair_grade d" if "x\<in>biv_support R" for x
   using dmax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
 have Fb: "pair_weight 1 (-1) x\<le>pair_grade e" if "x\<in>biv_support F" for x
   using emax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
 have bound: "pair_weight 1 (-1) d\<le>pair_grade d+pair_grade e-(1+(-1))"
   by (rule poisson_support_weight_le[OF Rb Fb db])
 show ?thesis using bound by (simp only: corner_diagonal_weight_eq_grade; arith)
qed

lemma poisson_companion_unique_top_not_collinear:
 fixes rho sigma::int and R F::"complex bivariate"
 assumes companion: "biv_poisson R F=R"
 and d: "d\<in>biv_support R" and e: "e\<in>biv_support F"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma d"
 and emax: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma e"
 and du: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x=pair_weight rho sigma d \<Longrightarrow> x=d"
 and eu: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_weight rho sigma x=pair_weight rho sigma e \<Longrightarrow> x=e"
 and degree: "pair_weight rho sigma e=rho+sigma"
 shows "(of_nat(snd d)::complex)* of_nat(fst e)- of_nat(fst d)* of_nat(snd e)\<noteq>0"
proof
 assume parallel: "(of_nat(snd d)::complex)* of_nat(fst e)- of_nat(fst d)* of_nat(snd e)=0"
 have Rt:
   "weighted_component rho sigma (pair_weight rho sigma d) R=biv_monom(biv_coeff R (fst d)(snd d))(fst d)(snd d)"
   by (rule endpoint_unique_top_component[OF d du])
 have Ft:
   "weighted_component rho sigma (pair_weight rho sigma e) F=biv_monom(biv_coeff F (fst e)(snd e))(fst e)(snd e)"
   by (rule endpoint_unique_top_component[OF e eu])
 have index: "pair_weight rho sigma d+pair_weight rho sigma e-(rho+sigma)=pair_weight rho sigma d"
   using degree by arith
 have topformula: "weighted_component rho sigma
   (pair_weight rho sigma d+pair_weight rho sigma e-(rho+sigma)) (biv_poisson R F)=
   biv_poisson (weighted_component rho sigma (pair_weight rho sigma d) R)
     (weighted_component rho sigma (pair_weight rho sigma e) F)"
   by (rule poisson_weighted_component_of_bounds[OF dmax emax])
 have monomial_zero: "biv_poisson
   (biv_monom(biv_coeff R (fst d)(snd d))(fst d)(snd d))
   (biv_monom(biv_coeff F (fst e)(snd e))(fst e)(snd e))=0"
   by (simp add: poisson_monomial_general parallel)
 have top: "weighted_component rho sigma (pair_weight rho sigma d) R=0"
   using topformula monomial_zero by (simp only: index companion Rt Ft)
 have coeff: "biv_coeff R (fst d)(snd d)\<noteq>0" using d by (simp add: biv_support_def)
 show False using top coeff by (simp add: Rt)
qed

lemma poisson_companion_no_two_diagonal_tops:
 fixes R F::"complex bivariate"
 assumes companion: "biv_poisson R F=R" and d: "d\<in>biv_support R" and e: "e\<in>biv_support F"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x\<le>pair_grade d"
 and emax: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x\<le>pair_grade e"
 and du: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x=pair_grade d \<Longrightarrow> x=d"
 and eu: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x=pair_grade e \<Longrightarrow> x=e"
 and dd: "fst d=snd d" and ed: "fst e=snd e"
 shows False
proof -
 have dmaxw: "pair_weight 1 (-1) x\<le>pair_weight 1 (-1) d" if "x\<in>biv_support R" for x
   using dmax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
 have emaxw: "pair_weight 1 (-1) x\<le>pair_weight 1 (-1) e" if "x\<in>biv_support F" for x
   using emax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
 have duw: "x=d" if "x\<in>biv_support R" and "pair_weight 1 (-1) x=pair_weight 1 (-1) d" for x
   using du that by (simp only: corner_diagonal_weight_eq_grade; blast)
 have euw: "x=e" if "x\<in>biv_support F" and "pair_weight 1 (-1) x=pair_weight 1 (-1) e" for x
   using eu that by (simp only: corner_diagonal_weight_eq_grade; blast)
 have degree: "pair_weight 1 (-1) e=1+(-1)" by (simp add: pair_weight_def ed)
 have ne: "(of_nat(snd d)::complex)* of_nat(fst e)- of_nat(fst d)* of_nat(snd e)\<noteq>0"
   by (rule poisson_companion_unique_top_not_collinear[OF companion d e dmaxw emaxw duw euw degree])
 show False using ne by (simp add: dd ed)
qed

lemma poisson_companion_no_diagonal_unique_top:
 fixes R F::"complex bivariate"
 assumes companion: "biv_poisson R F=R" and d: "d\<in>biv_support R" and e: "e\<in>biv_support F"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x\<le>pair_grade d"
 and emax: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x\<le>pair_grade e"
 and du: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x=pair_grade d \<Longrightarrow> x=d"
 and eu: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x=pair_grade e \<Longrightarrow> x=e"
 and dd: "fst d=snd d" and dp: "0<fst d"
 shows False
proof -
 have dg: "pair_grade d=0" by (simp add: pair_grade_def dd)
 have eg: "0\<le>pair_grade e"
   by (rule poisson_companion_top_grade_nonnegative[OF companion d dmax emax])
 show False
 proof (cases "pair_grade e=0")
   case True
   have ed: "fst e=snd e" using True by (simp add: pair_grade_def)
   show False
     by (rule poisson_companion_no_two_diagonal_tops[OF companion d e dmax emax du eu dd ed])
 next
   case False
   have ep: "0<pair_grade e" using eg False by arith
   have topR: "weighted_component 1 (-1) (pair_grade e) R=0"
   proof (rule biv_eqI)
     fix i j
     have zero: "pair_weight 1 (-1) (i,j)=pair_grade e \<Longrightarrow> biv_coeff R i j=0"
     proof -
       assume w: "pair_weight 1 (-1) (i,j)=pair_grade e"
       show "biv_coeff R i j=0"
       proof (rule ccontr)
         assume "biv_coeff R i j\<noteq>0"
         then have member: "(i,j)\<in>biv_support R" by (simp add: biv_support_def)
         have "pair_grade (i,j)\<le>0" using dmax[OF member] dg by simp
         then show False using w ep by (simp only: corner_diagonal_weight_eq_grade; arith)
       qed
     qed
     show "biv_coeff(weighted_component 1 (-1) (pair_grade e) R) i j=biv_coeff 0 i j"
       using zero by (simp add: weighted_component_coeff)
   qed
   have top:
     "weighted_component 1 (-1) (pair_weight 1 (-1) d+pair_weight 1 (-1) e-(1+(-1))) (biv_poisson R F)=0"
     by (simp only: companion corner_diagonal_weight_eq_grade dg; simp add: topR)
   have dmaxw: "pair_weight 1 (-1) x\<le>pair_weight 1 (-1) d" if "x\<in>biv_support R" for x
     using dmax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
   have emaxw: "pair_weight 1 (-1) x\<le>pair_weight 1 (-1) e" if "x\<in>biv_support F" for x
     using emax[OF that] by (simp only: corner_diagonal_weight_eq_grade)
   have duw: "x=d" if "x\<in>biv_support R" and "pair_weight 1 (-1) x=pair_weight 1 (-1) d" for x
     using du that by (simp only: corner_diagonal_weight_eq_grade; blast)
   have euw: "x=e" if "x\<in>biv_support F" and "pair_weight 1 (-1) x=pair_weight 1 (-1) e" for x
     using eu that by (simp only: corner_diagonal_weight_eq_grade; blast)
   have col: "(of_nat(snd d)::complex)* of_nat(fst e)- of_nat(fst d)* of_nat(snd e)=0"
     by (rule poisson_unique_maximizers_collinear_of_top_zero[OF top d e dmaxw emaxw duw euw])
   have dn: "(of_nat(snd d)::complex)\<noteq>0" using dp dd by simp
   have product: "(of_nat(snd d)::complex)*(of_nat(fst e)- of_nat(snd e))=0"
     using col by (simp add: dd algebra_simps)
   have equal: "(of_nat(fst e)::complex)= of_nat(snd e)" using product dn by auto
   have ed: "fst e=snd e" using equal by (simp only: of_nat_eq_iff)
   show False using ep by (simp add: pair_grade_def ed)
 qed
qed

lemma poisson_companion_no_diagonal_homogeneous_top:
 fixes rho sigma m n::int and R F::"complex bivariate"
 assumes sum: "rho+sigma\<noteq>0"
 and Rhom: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x=m"
 and Fhom: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_weight rho sigma x=n"
 and companion: "biv_poisson R F=R" and d: "d\<in>biv_support R" and e: "e\<in>biv_support F"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x\<le>pair_grade d"
 and emax: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_grade x\<le>pair_grade e"
 and dd: "fst d=snd d" and dp: "0<fst d"
 shows False
proof -
 have du: "x=d" if x: "x\<in>biv_support R" and g: "pair_grade x=pair_grade d" for x
   by (rule exponent_eq_of_grade_and_weight[OF sum g]) (use Rhom[OF x] Rhom[OF d] in simp)
 have eu: "x=e" if x: "x\<in>biv_support F" and g: "pair_grade x=pair_grade e" for x
   by (rule exponent_eq_of_grade_and_weight[OF sum g]) (use Fhom[OF x] Fhom[OF e] in simp)
 show False
   by (rule poisson_companion_no_diagonal_unique_top[OF companion d e dmax emax du eu dd dp])
qed

lemma poisson_companion_no_diagonal_homogeneous_max:
 fixes rho sigma m n::int and R F::"complex bivariate"
 assumes sum: "rho+sigma\<noteq>0"
 and Rhom: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x=m"
 and Fhom: "\<And>x. x\<in>biv_support F \<Longrightarrow> pair_weight rho sigma x=n"
 and companion: "biv_poisson R F=R" and d: "d\<in>biv_support R"
 and dmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_grade x\<le>pair_grade d"
 and dd: "fst d=snd d" and dp: "0<fst d"
 shows False
proof -
 have Rnz: "R\<noteq>0" using d by auto
 have Fnz: "F\<noteq>0" using companion Rnz by (auto simp: biv_poisson_def)
 have nonempty: "biv_support F\<noteq>{}" using Fnz by simp
 have maximum: "Max(pair_grade ` biv_support F)\<in>pair_grade ` biv_support F"
   by (rule Max_in) (use nonempty in auto)
 obtain e where e: "e\<in>biv_support F" and max: "pair_grade e=Max(pair_grade ` biv_support F)"
   using maximum by auto
 have emax: "pair_grade x\<le>pair_grade e" if "x\<in>biv_support F" for x
   unfolding max by (rule Max_ge) (use that in auto)
 show False
   by (rule poisson_companion_no_diagonal_homogeneous_top[OF sum Rhom Fhom companion d e dmax emax dd dp])
qed

section \<open>Poisson Homogeneous Weight\<close>

lemma homogeneous_component_eq:
  fixes f :: "complex bivariate"
  assumes "weighted_homogeneous rho sigma m f"
  shows "weighted_component rho sigma m f=f"
proof (rule biv_eqI)
  fix i j
  have nz: "biv_coeff f i j\<noteq>0 \<Longrightarrow> pair_weight rho sigma (i,j)=m"
    using assms by (auto simp: weighted_homogeneous_def biv_support_def)
  show "biv_coeff (weighted_component rho sigma m f) i j=biv_coeff f i j"
    using nz by (auto simp: weighted_component_coeff)
qed

lemma pderiv_weighted_homogeneous_signed:
  fixes f :: "complex bivariate"
  assumes "weighted_homogeneous rho sigma m f"
  shows "weighted_homogeneous rho sigma
    (m-(if is_y then sigma else rho)) (biv_deriv is_y f)"
proof -
  have eq: "weighted_component rho sigma
      (m-(if is_y then sigma else rho)) (biv_deriv is_y f)=biv_deriv is_y f"
    using biv_deriv_component[where is_y=is_y and rho=rho and sigma=sigma and m=m and p=f]
      homogeneous_component_eq[OF assms] by simp
  show ?thesis using weighted_component_homogeneous[of rho sigma
      "m-(if is_y then sigma else rho)" "biv_deriv is_y f"] eq by simp
qed

lemma poisson_weighted_homogeneous_signed:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
  shows "weighted_homogeneous rho sigma (m+n-(rho+sigma)) (biv_poisson f g)"
proof -
  have fb: "\<And>u. u\<in>biv_support f \<Longrightarrow> pair_weight rho sigma u\<le>m"
    using hf by (auto simp: weighted_homogeneous_def)
  have gb: "\<And>u. u\<in>biv_support g \<Longrightarrow> pair_weight rho sigma u\<le>n"
    using hg by (auto simp: weighted_homogeneous_def)
  have eq: "weighted_component rho sigma (m+n-(rho+sigma)) (biv_poisson f g)=biv_poisson f g"
    using poisson_weighted_component_of_bounds[where p=f and q=g, OF fb gb]
      homogeneous_component_eq[OF hf] homogeneous_component_eq[OF hg] by simp
  show ?thesis using weighted_component_homogeneous[of rho sigma
      "m+n-(rho+sigma)" "biv_poisson f g"] eq by simp
qed

section \<open>Pure Grade Commutator\<close>

lemma pure_total_leading_nonzero:
 fixes T :: "complex poly_operator"
 assumes carrier: "T\<in>weyl_algebra" and nonzero: "T\<noteq>0"
 shows "leading_form 1 1 T\<noteq>0"
proof -
 have symbol: "pbw_symbol T\<noteq>0"
 proof
  assume zero: "pbw_symbol T=0"
  have "T=0" by (rule weyl_symbol_injective[OF carrier _])
    (use zero in \<open>simp_all add: weyl_algebra_def\<close>)
  then show False using nonzero by contradiction
 qed
 have degree: "weighted_degree 1 1 (pbw_symbol T)=bot.Value (v_degree 1 1 T)"
   using symbol by (cases "weighted_degree 1 1 (pbw_symbol T)")
     (simp_all add: v_degree_def)
 show ?thesis unfolding leading_form_def by (rule weighted_top_component_nonzero[OF degree])
qed

lemma pure_total_leading_monomial:
 fixes T :: "complex poly_operator"
 assumes carrier: "T\<in>weyl_algebra" and nonzero: "T\<noteq>0"
   and grade: "\<And>u. u\<in>biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u=j"
 shows "\<exists>d a. leading_form 1 1 T=biv_monom a (fst d) (snd d) \<and> a\<noteq>0 \<and> pair_grade d=j"
proof -
 let ?F="leading_form 1 1 T"
 have nonzero_face: "?F\<noteq>0" by (rule pure_total_leading_nonzero[OF carrier nonzero])
 have nonempty: "biv_support ?F\<noteq>{}" using nonzero_face by simp
 obtain d where d: "d\<in>biv_support ?F" using nonempty by blast
 have hom: "weighted_homogeneous 1 1 (v_degree 1 1 T) ?F"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have injective: "inj_on pair_grade (biv_support ?F)"
   by (rule grade_injective_on_homogeneous_face[OF _ hom]) simp
 have full: "d\<in>biv_support (pbw_symbol T)"
   using d weighted_component_support_subset[of 1 1 "v_degree 1 1 T" "pbw_symbol T"]
   by (simp only: leading_form_def; blast)
 have dg: "pair_grade d=j" by (rule grade[OF full])
 have unique: "u=d" if "u\<in>biv_support ?F" for u
 proof -
  have ug: "pair_grade u=j"
    by (rule grade)
       (use that weighted_component_support_subset[of 1 1 "v_degree 1 1 T" "pbw_symbol T"]
           in \<open>simp only: leading_form_def; blast\<close>)
  show ?thesis by (rule inj_onD[OF injective _ that d]) (simp only: ug dg)
 qed
 have representation: "?F=biv_monom (biv_coeff ?F (fst d) (snd d)) (fst d) (snd d)"
 proof (rule biv_eqI)
  fix i k
  show "biv_coeff ?F i k=biv_coeff (biv_monom (biv_coeff ?F (fst d) (snd d)) (fst d) (snd d)) i k"
  proof (cases "(i,k)=d")
   case True then show ?thesis by (cases d) simp
  next
   case False
   have "(i,k)\<notin>biv_support ?F" using unique False by blast
   then have "biv_coeff ?F i k=0" by (simp add: biv_support_def)
   then show ?thesis using False by (auto simp: prod_eq_iff)
  qed
 qed
 have coefficient: "biv_coeff ?F (fst d) (snd d)\<noteq>0" using d by (simp add: biv_support_def)
 show ?thesis using representation coefficient dg by blast
qed

lemma pureGrade_minusOne_positive_commutator_ne_zero:
 fixes P Q :: "complex poly_operator" and j :: nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and positive: "0<j" and pnz: "P\<noteq>0" and qnz: "Q\<noteq>0"
   and pg: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u=-1"
   and qg: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u=int j"
 shows "op_comp Q P-op_comp P Q\<noteq>0"
proof -
 obtain d a where df: "leading_form 1 1 Q=biv_monom a (fst d) (snd d)"
   and an: "a\<noteq>0" and dg: "pair_grade d=int j"
   using pure_total_leading_monomial[OF Q qnz qg] by blast
 obtain e b where ef: "leading_form 1 1 P=biv_monom b (fst e) (snd e)"
   and bn: "b\<noteq>0" and eg: "pair_grade e=-1"
   using pure_total_leading_monomial[OF P pnz pg] by blast
 have dc: "fst d=snd d+j" using dg by (simp add: pair_grade_def; arith)
 have ec: "snd e=fst e+1" using eg by (simp add: pair_grade_def; arith)
 have positive_product: "0<j*(fst e+1)" by (rule mult_pos_pos[OF positive]) simp
 have positive_sum: "0<snd d+j*(fst e+1)" using positive_product by arith
 have cast_nonzero: "(of_nat (snd d+j*(fst e+1))::complex)\<noteq>0"
   using positive_sum by (simp only: of_nat_eq_0_iff; arith)
 have determinant: "(of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e)=
   -of_nat (snd d+j*(fst e+1))"
   by (simp add: dc ec algebra_simps)
 have coefficient_nonzero:
   "((of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e))*(a*b)\<noteq>0"
   using cast_nonzero an bn by (simp only: determinant mult_eq_0_iff neg_equal_0_iff_equal; blast)
 have bracket: "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)\<noteq>0"
 proof
  assume zero: "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)=0"
  have coefficient_zero:
    "((of_nat(snd d)::complex)*of_nat(fst e)-of_nat(fst d)*of_nat(snd e))*(a*b)=0"
   using arg_cong[OF zero, of "\<lambda>F. biv_coeff F (fst d+fst e-1) (snd d+snd e-1)"]
   by (simp only: df ef poisson_monomial_general endpoint_biv_smult_monom; simp)
  show False using coefficient_zero coefficient_nonzero by contradiction
 qed
 show ?thesis
 proof
  assume zero: "op_comp Q P-op_comp P Q=0"
  have top: "leading_form 1 1 (op_comp Q P-op_comp P Q)=
    biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)"
    using leading_form_commutator[OF P Q _ bracket] by auto
  have "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)=0" using top zero
    by (simp add: leading_form_def)
  then show False using bracket by contradiction
 qed
qed

section \<open>Poisson Fixed Point Weight\<close>

definition fixedPointEuler :: "int \<Rightarrow> int \<Rightarrow> complex bivariate \<Rightarrow> complex bivariate" where
  "fixedPointEuler rho sigma F =
    smult [:of_int rho:] (biv_monom 1 1 0*biv_dx F) +
    smult [:of_int sigma:] (biv_monom 1 0 1*biv_dy F)"

lemma joseph_smult_constant:
  "smult [:c:] (F::complex bivariate)=[:[:c:]:]*F"
  by simp

lemma fixedPointEuler_mul:
  "fixedPointEuler rho sigma (F*G)=fixedPointEuler rho sigma F*G + F*fixedPointEuler rho sigma G"
  by (simp only: fixedPointEuler_def biv_dx_mult biv_dy_mult joseph_smult_constant)
    algebra

lemma biv_coeff_monom_left_mult:
  "biv_coeff (biv_monom c a b * (F::complex bivariate)) i j =
    (if j<b then 0 else if i<a then 0 else c*biv_coeff F (i-a) (j-b))"
  by (cases "j<b")
    (simp_all only: biv_coeff_def biv_monom_def coeff_monom_mult if_True if_False coeff_0)

lemma fixedPointEuler_coeff:
  "biv_coeff (fixedPointEuler rho sigma F) i j =
    of_int (pair_weight rho sigma (i,j))*biv_coeff F i j"
  by (simp only: fixedPointEuler_def biv_coeff_add biv_coeff_smult
      biv_coeff_monom_left_mult;
      cases i; cases j)
    (simp_all add: biv_dx_coeff biv_dy_coeff pair_weight_def algebra_simps)

lemma fixedPointEuler_of_homogeneous:
  assumes hom: "weighted_homogeneous rho sigma m F"
  shows "fixedPointEuler rho sigma F=smult [:of_int m:] F"
proof (rule biv_eqI)
  fix i j
  have nz: "biv_coeff F i j\<noteq>0 \<Longrightarrow> pair_weight rho sigma (i,j)=m"
    using hom by (auto simp: weighted_homogeneous_def biv_support_def)
  show "biv_coeff (fixedPointEuler rho sigma F) i j=biv_coeff (smult [:of_int m:] F) i j"
    using nz by (cases "biv_coeff F i j=0") (simp_all add: fixedPointEuler_coeff)
qed

lemma homogeneous_of_fixedPointEuler:
  assumes eq: "fixedPointEuler rho sigma F=smult [:of_int m:] F"
  shows "weighted_homogeneous rho sigma m F"
proof (unfold weighted_homogeneous_def, intro ballI)
  fix u assume mem: "u\<in>biv_support F"
  have nz: "biv_coeff F (fst u) (snd u)\<noteq>0"
    using mem by (simp add: biv_support_def)
  have eqc: "biv_coeff (fixedPointEuler rho sigma F) (fst u) (snd u)=
      biv_coeff (smult [:of_int m:] F) (fst u) (snd u)"
    using eq by simp
  have cast: "(of_int (pair_weight rho sigma u)::complex)=of_int m"
    using eqc nz by (simp add: fixedPointEuler_coeff)
  show "pair_weight rho sigma u=m" using cast by simp
qed

lemma weighted_homogeneous_quotient_of_product:
  fixes f g h F :: "complex bivariate"
  assumes hh: "h\<noteq>0"
    and hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hhw: "weighted_homogeneous rho sigma r h"
    and hdiv: "h*F=f*g"
  shows "weighted_homogeneous rho sigma (m+n-r) F"
proof -
  have Ef: "fixedPointEuler rho sigma f=smult [:of_int m:] f"
    by (rule fixedPointEuler_of_homogeneous[OF hf])
  have Eg: "fixedPointEuler rho sigma g=smult [:of_int n:] g"
    by (rule fixedPointEuler_of_homogeneous[OF hg])
  have Eh: "fixedPointEuler rho sigma h=smult [:of_int r:] h"
    by (rule fixedPointEuler_of_homogeneous[OF hhw])
  have shift: "([:[:of_int (m+n-r):]:]::complex bivariate)=
      [:[:of_int m:]:]+[:[:of_int n:]:]-[:[:of_int r:]:]"
    by simp
  have he: "h*fixedPointEuler rho sigma F = h*smult [:of_int (m+n-r):] F"
  proof -
    have "h*fixedPointEuler rho sigma F =
        fixedPointEuler rho sigma (h*F)-fixedPointEuler rho sigma h*F"
      by (simp only: fixedPointEuler_mul) simp
    also have "... = fixedPointEuler rho sigma (f*g)-smult [:of_int r:] (h*F)"
      by (simp add: hdiv Eh)
    also have "... = smult [:of_int (m+n-r):] (h*F)"
      by (simp only: fixedPointEuler_mul Ef Eg joseph_smult_constant shift hdiv)
        (rule biv_eqI; simp add: algebra_simps)
    also have "... = h*smult [:of_int (m+n-r):] F"
      by (simp only: joseph_smult_constant) algebra
    finally show ?thesis .
  qed
  have "fixedPointEuler rho sigma F=smult [:of_int (m+n-r):] F"
    using he by (simp only: mult_left_cancel[OF hh])
  then show ?thesis by (rule homogeneous_of_fixedPointEuler)
qed

lemma poisson_homogeneous_fixed_point_of_division:
  fixes f g h F :: "complex bivariate"
  assumes hh: "h\<noteq>0"
    and hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hhw: "weighted_homogeneous rho sigma (m+n-(rho+sigma)) h"
    and hbr: "biv_poisson f g=h" and hcentral: "biv_poisson f h=0"
    and hdiv: "h*F=f*g"
  shows "biv_poisson f F=f \<and> weighted_homogeneous rho sigma (rho+sigma) F"
proof
  show "biv_poisson f F=f" by (rule poisson_fixed_point_of_division[OF hh hbr hcentral hdiv])
  have hom: "weighted_homogeneous rho sigma (m+n-(m+n-(rho+sigma))) F"
    by (rule weighted_homogeneous_quotient_of_product[OF hh hf hg hhw hdiv])
  have "m+n-(m+n-(rho+sigma))=rho+sigma" by arith
  then show "weighted_homogeneous rho sigma (rho+sigma) F" using hom by simp
qed

lemma poisson_fixed_point_of_two_brackets_and_division:
  fixes f g F :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hbr: "biv_poisson f g\<noteq>0"
    and hsecond: "biv_poisson f (biv_poisson f g)=0"
    and hdiv: "biv_poisson f g*F=f*g"
  shows "biv_poisson f F=f \<and> weighted_homogeneous rho sigma (rho+sigma) F"
  by (rule poisson_homogeneous_fixed_point_of_division[OF hbr hf hg
      poisson_weighted_homogeneous_signed[OF hf hg] refl hsecond hdiv])

section \<open>Homogeneous Root\<close>

lemma signedEuler_coeff_explicit:
 fixes F::"complex bivariate"
 shows "biv_coeff (smult [:of_int rho:] (biv_monom 1 1 0*biv_dx F)+
   smult [:of_int sigma:] (biv_monom 1 0 1*biv_dy F)) i j =
   of_int (pair_weight rho sigma (i,j))*biv_coeff F i j"
 by (simp only: fixedPointEuler_def[symmetric] fixedPointEuler_coeff)

lemma homogeneous_root_euler_power_cleared:
 fixes S::"complex bivariate"
 shows "S*fixedPointEuler rho sigma (S^d)=
   of_nat d*S^d*fixedPointEuler rho sigma S"
proof (induction d)
 case 0
 have Euler_one: "fixedPointEuler rho sigma (1::complex bivariate)=0"
 proof (rule biv_eqI)
   fix i j
   show "biv_coeff(fixedPointEuler rho sigma (1::complex bivariate)) i j=biv_coeff 0 i j"
     by (simp only: fixedPointEuler_coeff; cases i; cases j)
        (simp_all add: biv_coeff_def pair_weight_def)
 qed
 then show ?case by simp
next
 case (Suc d)
 have expand: "S*fixedPointEuler rho sigma (S^Suc d)=
   S*(fixedPointEuler rho sigma (S^d)*S+S^d*fixedPointEuler rho sigma S)"
   by (simp only: power_Suc fixedPointEuler_mul; algebra)
 have multiplied: "(S*fixedPointEuler rho sigma (S^d))*S=
   (of_nat d*S^d*fixedPointEuler rho sigma S)*S"
   by (rule arg_cong[OF Suc.IH])
 have "S*fixedPointEuler rho sigma (S^Suc d)=
   (S*fixedPointEuler rho sigma (S^d))*S+S*S^d*fixedPointEuler rho sigma S"
   by (simp only: expand; algebra)
 also have "...=(of_nat d*S^d*fixedPointEuler rho sigma S)*S+
   S*S^d*fixedPointEuler rho sigma S"
   by (simp only: multiplied)
 also have "...=of_nat(Suc d)*S^Suc d*fixedPointEuler rho sigma S"
   by (simp only: of_nat_Suc power_Suc; algebra)
 finally show ?case .
qed

lemma weighted_homogeneous_root_of_power:
 fixes S::"complex bivariate"
 assumes S: "S\<noteq>0" and d: "0<d"
 and power: "weighted_homogeneous rho sigma N (S^d)"
 shows "\<exists>m::int. weighted_homogeneous rho sigma m S \<and> N=int d*m"
proof -
 have Euler: "fixedPointEuler rho sigma (S^d)=[:[:of_int N:]:]*S^d"
   using fixedPointEuler_of_homogeneous[OF power]
   by (simp only: joseph_smult_constant)
 have equality: "S*([:[:of_int N:]:]*S^d)=of_nat d*S^d*fixedPointEuler rho sigma S"
   using homogeneous_root_euler_power_cleared[of S rho sigma d] by (simp only: Euler)
 have expanded: "S^d*(of_nat d*fixedPointEuler rho sigma S-[:[:of_int N:]:]*S)=
   of_nat d*S^d*fixedPointEuler rho sigma S-S*([:[:of_int N:]:]*S^d)"
   by (simp add: algebra_simps)
 have product: "S^d*(of_nat d*fixedPointEuler rho sigma S-[:[:of_int N:]:]*S)=0"
   using expanded by (simp only: equality diff_self)
 have cancel: "of_nat d*fixedPointEuler rho sigma S=[:[:of_int N:]:]*S"
   using product S by simp
 have weight: "int d*pair_weight rho sigma e=N" if "e\<in>biv_support S" for e
 proof -
   have nz: "biv_coeff S (fst e)(snd e)\<noteq>0" using that by (simp add: biv_support_def)
   have coeff: "biv_coeff (of_nat d*fixedPointEuler rho sigma S) (fst e)(snd e)=
     biv_coeff ([:[:of_int N:]:]*S) (fst e)(snd e)" using cancel by simp
   have cast: "(of_nat d::complex)* of_int(pair_weight rho sigma e)= of_int N"
     using coeff nz by (simp add: of_nat_poly fixedPointEuler_coeff)
   have natural_cast: "(of_int(int d)::complex)=of_nat d" by simp
   have "(of_int(int d*pair_weight rho sigma e)::complex)= of_int N"
     using cast by (simp only: of_int_mult natural_cast)
   then show ?thesis by (simp only: of_int_eq_iff)
 qed
 obtain e where e: "e\<in>biv_support S" using S by (metis biv_support_empty_iff all_not_in_conv)
 let ?m="pair_weight rho sigma e"
 have hom: "weighted_homogeneous rho sigma ?m S"
   unfolding weighted_homogeneous_def
 proof (intro ballI)
   fix f assume f: "f\<in>biv_support S"
   have "int d*pair_weight rho sigma f=int d*?m" using weight[OF f] weight[OF e] by simp
   then show "pair_weight rho sigma f=?m" using d by simp
 qed
 show ?thesis by (intro exI[of _ ?m] conjI hom) (use weight[OF e] in simp)
qed

section \<open>Poisson Euler Bracket\<close>

lemma homogeneous_poisson_euler_bracket_identities:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
  shows "([:[:of_int m:]:]*f*biv_dx g-[:[:of_int n:]:]*g*biv_dx f =
      [:[:of_int sigma:]:]*biv_monom 1 0 1*biv_poisson f g) \<and>
    ([:[:of_int m:]:]*f*biv_dy g-[:[:of_int n:]:]*g*biv_dy f =
      -[:[:of_int rho:]:]*biv_monom 1 1 0*biv_poisson f g)"
proof -
  note Ef = fixedPointEuler_of_homogeneous[OF hf]
  note Eg = fixedPointEuler_of_homogeneous[OF hg]
  have Ef': "[:[:of_int rho:]:]*biv_monom 1 1 0*biv_dx f +
      [:[:of_int sigma:]:]*biv_monom 1 0 1*biv_dy f=[:[:of_int m:]:]*f"
    using Ef by (simp only: fixedPointEuler_def joseph_smult_constant) algebra
  have Eg': "[:[:of_int rho:]:]*biv_monom 1 1 0*biv_dx g +
      [:[:of_int sigma:]:]*biv_monom 1 0 1*biv_dy g=[:[:of_int n:]:]*g"
    using Eg by (simp only: fixedPointEuler_def joseph_smult_constant) algebra
  show ?thesis unfolding biv_poisson_def using Ef' Eg' by algebra
qed

lemma pderiv_power_cleared:
  fixes u :: "complex bivariate"
  shows "u*biv_deriv is_y (u^a)=of_nat a*u^a*biv_deriv is_y u"
proof (cases a)
  case 0
  show ?thesis by (simp add: 0 biv_deriv_def)
next
  case (Suc k)
  have dpow: "biv_deriv is_y (u^Suc k)=of_nat (Suc k)*u^k*biv_deriv is_y u"
    by (cases is_y)
      (simp_all only: biv_deriv_def if_True if_False biv_dx_power_Suc biv_dy_power_Suc)
  show ?thesis by (simp only: Suc dpow) (simp add: power_Suc algebra_simps)
qed

lemma cleared_factor_derivative_identity:
  fixes u F G :: "complex bivariate"
  shows "u*([:[:of_int m:]:]*(u^a*F)*biv_deriv is_y (u^b*G)-
      [:[:of_int n:]:]*(u^b*G)*biv_deriv is_y (u^a*F)) =
    u^(a+b)*([:[:of_int m*of_nat b-of_int n*of_nat a:]:]*F*G*biv_deriv is_y u +
      u*([:[:of_int m:]:]*F*biv_deriv is_y G-[:[:of_int n:]:]*G*biv_deriv is_y F))"
proof -
  note ha = pderiv_power_cleared[where u=u and is_y=is_y and a=a]
  note hb = pderiv_power_cleared[where u=u and is_y=is_y and a=b]
  have deriv_mult: "biv_deriv is_y (p*q)=biv_deriv is_y p*q+p*biv_deriv is_y q" for p q
    by (cases is_y) (simp_all add: biv_deriv_def biv_dx_mult biv_dy_mult)
  have scalar: "([:[:of_int m*of_nat b-of_int n*of_nat a:]:]::complex bivariate)=
      [:[:of_int m:]:]*of_nat b-[:[:of_int n:]:]*of_nat a"
    by (simp add: of_nat_poly)
  have "u*([:[:of_int m:]:]*(u^a*F)*biv_deriv is_y (u^b*G)-
      [:[:of_int n:]:]*(u^b*G)*biv_deriv is_y (u^a*F)) =
      [:[:of_int m:]:]*u^a*F*G*(u*biv_deriv is_y (u^b))-
      [:[:of_int n:]:]*u^b*G*F*(u*biv_deriv is_y (u^a))+
      u*([:[:of_int m:]:]*u^a*F*u^b*biv_deriv is_y G-
        [:[:of_int n:]:]*u^b*G*u^a*biv_deriv is_y F)"
    by (simp only: deriv_mult) (simp add: algebra_simps)
  also have "... = u^(a+b)*
      (([:[:of_int m:]:]*of_nat b-[:[:of_int n:]:]*of_nat a)*F*G*biv_deriv is_y u+
      u*([:[:of_int m:]:]*F*biv_deriv is_y G-[:[:of_int n:]:]*G*biv_deriv is_y F))"
    by (simp only: ha hb power_add) (simp add: algebra_simps)
  also have "... = u^(a+b)*
      ([:[:of_int m*of_nat b-of_int n*of_nat a:]:]*F*G*biv_deriv is_y u+
      u*([:[:of_int m:]:]*F*biv_deriv is_y G-[:[:of_int n:]:]*G*biv_deriv is_y F))"
    by (simp only: scalar)
  finally show ?thesis .
qed

lemma prime_high_bracket_forces_multiplicity_resonance:
  fixes u F G h t :: "complex bivariate"
  assumes hu: "prime_elem u"
    and hF: "\<not>u dvd F" and hG: "\<not>u dvd G"
    and hdu: "\<not>u dvd biv_deriv is_y u"
    and hhigh: "u^(a+b) dvd h"
    and he: "[:[:of_int m:]:]*(u^a*F)*biv_deriv is_y (u^b*G)-
      [:[:of_int n:]:]*(u^b*G)*biv_deriv is_y (u^a*F)=t*h"
  shows "m*int b=n*int a"
proof -
  obtain H where hH: "h=u^(a+b)*H" using hhigh by (auto simp: dvd_def)
  let ?c = "(of_int m::complex)*of_nat b-of_int n*of_nat a"
  let ?C = "([:[:?c:]:]::complex bivariate)"
  let ?K = "[:[:of_int m:]:]*F*biv_deriv is_y G-[:[:of_int n:]:]*G*biv_deriv is_y F"
  have nz: "u^(a+b)\<noteq>0" using hu by (simp add: prime_elem_def)
  have factor: "u^(a+b)*(?C*F*G*biv_deriv is_y u+u*?K)=u^(a+b)*(u*t*H)"
  proof -
    have "u^(a+b)*(?C*F*G*biv_deriv is_y u+u*?K)=
        u*([:[:of_int m:]:]*(u^a*F)*biv_deriv is_y (u^b*G)-
          [:[:of_int n:]:]*(u^b*G)*biv_deriv is_y (u^a*F))"
      by (rule cleared_factor_derivative_identity[symmetric])
    also have "...=u*(t*h)" by (simp only: he)
    also have "...=u^(a+b)*(u*t*H)" by (simp only: hH) (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have hc: "?C*F*G*biv_deriv is_y u+u*?K=u*t*H"
    using factor by (simp only: mult_left_cancel[OF nz])
  have hd: "u dvd ?C*F*G*biv_deriv is_y u"
  proof -
    have "?C*F*G*biv_deriv is_y u=u*t*H-u*?K" using hc by (simp only: eq_diff_eq)
    also have "...=u*(t*H-?K)" by (simp add: algebra_simps)
    finally have "?C*F*G*biv_deriv is_y u=u*(t*H-?K)" .
    then show ?thesis by (auto simp: dvd_def)
  qed
  have hcc: "u dvd ?C"
    using hd hF hG hdu by (simp only: prime_elem_dvd_mult_iff[OF hu]) blast
  have czero: "?c=0"
  proof (rule ccontr)
    assume "?c\<noteq>0"
    then have unit: "?C*[:[:inverse ?c:]:]=1" by (simp add: one_pCons)
    have "?C dvd 1" unfolding dvd_def
      by (rule exI[of _ "[:[:inverse ?c:]:]"]) (rule sym[OF unit])
    then have "u dvd 1" by (rule dvd_trans[OF hcc])
    then show False using prime_elem_not_unit[OF hu] by contradiction
  qed
  have cast: "(of_int (m*int b)::complex)=of_int (n*int a)"
    using czero by simp
  show ?thesis using cast by (simp only: of_int_eq_iff)
qed

section \<open>Poisson Prime Derivative\<close>

lemma prime_polynomial_pderiv_not_dvd:
  fixes u :: "complex bivariate"
  assumes hu: "prime_elem u"
  shows "\<exists>is_y. \<not>u dvd biv_deriv is_y u"
proof (rule ccontr)
  assume hn: "\<not>(\<exists>is_y. \<not>u dvd biv_deriv is_y u)"
  have all: "\<forall>is_y. u dvd biv_deriv is_y u" using hn by blast
  have dy0: "u dvd biv_deriv True u" using all by (rule spec)
  have dx0: "u dvd biv_deriv False u" using all by (rule spec)
  have dy: "u dvd biv_dy u" using dy0 by (simp only: biv_deriv_def if_True)
  have dx: "u dvd biv_dx u" using dx0 by (simp only: biv_deriv_def if_False)
  have deg_u: "degree u=0" using dy by (simp add: biv_dy_def)
  let ?v = "coeff u 0"
  have outer: "u=[:?v:]" using degree_0_id[OF deg_u] by simp
  have deriv_outer: "biv_dx u=[:pderiv ?v:]"
  proof -
    have "biv_dx u=biv_dx [:?v:]" using outer by (rule arg_cong)
    then show ?thesis by (simp add: biv_dx_def map_poly_pCons)
  qed
  have constant_dvd: "[:?v:] dvd [:pderiv ?v:]" using dx outer deriv_outer by metis
  have all_coeff: "\<forall>n. ?v dvd coeff [:pderiv ?v:] n"
    by (rule const_poly_dvd_iff[THEN iffD1, OF constant_dvd])
  have at_zero: "?v dvd coeff [:pderiv ?v:] 0" using all_coeff by (rule spec)
  have inner_dvd: "?v dvd pderiv ?v" using at_zero by simp
  have deg_v: "degree ?v=0" using inner_dvd by simp
  let ?c = "coeff ?v 0"
  have inner: "?v=[:?c:]" using degree_0_id[OF deg_v] by simp
  have constant_inner: "[:?v:]=[:[:?c:]:]" using inner by (rule arg_cong)
  have double: "u=[:[:?c:]:]" by (rule trans[OF outer constant_inner])
  have unz: "u\<noteq>0" using hu by (simp add: prime_elem_def)
  have cnz: "?c\<noteq>0"
  proof
    assume cz: "?c=0"
    have "[:[:?c:]:]=(0::complex bivariate)" by (simp only: cz pCons_0_0)
    then show False using double unz by metis
  qed
  have product: "u*[:[:inverse ?c:]:]=[:[:?c:]:]*[:[:inverse ?c:]:]"
    using double by (rule arg_cong)
  have unit: "u*[:[:inverse ?c:]:]=1" using product cnz by (simp add: one_pCons)
  have "u dvd 1" by (rule dvdI[of _ _ "[:[:inverse ?c:]:]"]) (use unit in simp)
  then show False using prime_elem_not_unit[OF hu] by contradiction
qed

end
