theory Crossing_Base_Exclusions
  imports Bivariate_Weighted_Symbols One_Sided_Face_Adapters
    Poisson_Bracket_Structure Scalar_Companion_Classification
begin

text \<open>Horizontal and strict crossing face bases, lattice shapes, substitution
derivatives, opposite crossing bases, and strict crossing exclusion.\<close>

section \<open>Horizontal Crossing Exclusion\<close>

text \<open>Horizontal crossing exclusion. The horizontal first face has the form
\<open>Y * A(Y)\<close> with mate \<open>X * B(Y)\<close>; degree-zero rigidity follows from the
univariate product-degree obstruction under the scalar-free condition.\<close>

definition horizontal_embedding :: "complex poly\<Rightarrow>complex bivariate" where
  "horizontal_embedding A=map_poly (\<lambda>c. [:c:]) A"

lemma horizontal_embedding_coeff:
  "biv_coeff (horizontal_embedding A) i j=(if i=0 then coeff A j else 0)"
  by (cases i) (simp_all add: horizontal_embedding_def biv_coeff_def coeff_map_poly coeff_pCons)
lemma horizontal_embedding_zero [simp]: "horizontal_embedding 0=0"
  by (simp add: horizontal_embedding_def)
lemma horizontal_embedding_one [simp]: "horizontal_embedding 1=1"
  by (simp add: horizontal_embedding_def)
lemma horizontal_embedding_injective:
  "horizontal_embedding A=horizontal_embedding B \<Longrightarrow> A=B"
proof -
  assume equal: "horizontal_embedding A=horizontal_embedding B"
  show "A=B"
  proof (rule poly_eqI)
    fix j
    have "biv_coeff (horizontal_embedding A) 0 j=biv_coeff (horizontal_embedding B) 0 j"
      using equal by simp
    then show "coeff A j=coeff B j" by (simp add: horizontal_embedding_coeff)
  qed
qed
lemma horizontal_embedding_mult:
  "horizontal_embedding (A*B)=horizontal_embedding A*horizontal_embedding B"
  unfolding horizontal_embedding_def by (rule map_poly_hom_mult[OF constant_polynomial_hom])
lemma horizontal_embedding_X:
  "horizontal_embedding [:0,1:]=biv_monom 1 0 1"
  proof (rule biv_eqI)
  fix i j
  show "biv_coeff (horizontal_embedding [:0,1:]) i j=biv_coeff (biv_monom 1 0 1) i j"
    by (cases j; cases i) (simp_all add: horizontal_embedding_coeff coeff_pCons split: nat.splits)
qed
lemma horizontal_embedding_const:
  "horizontal_embedding [:c:]=biv_monom c 0 0"
  proof (rule biv_eqI)
  fix i j
  show "biv_coeff (horizontal_embedding [:c:]) i j=biv_coeff (biv_monom c 0 0) i j"
    by (cases j) (simp_all add: horizontal_embedding_coeff coeff_pCons)
qed
lemma horizontal_embedding_derivative:
  "biv_dy (horizontal_embedding A)=horizontal_embedding (pderiv A)"
  by (rule biv_eqI) (simp add: biv_dy_coeff horizontal_embedding_coeff coeff_pderiv)
lemma horizontal_embedding_dx_zero:
  "biv_dx (horizontal_embedding A)=0"
  by (rule biv_eqI) (simp add: biv_dx_coeff horizontal_embedding_coeff)
lemma horizontal_x_embedding_coeff:
  "biv_coeff (biv_monom 1 1 0*horizontal_embedding B) i j=(if i=1 then coeff B j else 0)"
  by (cases i)
     (simp_all add: biv_coeff_def horizontal_embedding_def biv_monom_def monom_0 monom_altdef
         coeff_map_poly coeff_pCons split: nat.splits)
lemma horizontal_x_embedding_dx:
  "biv_dx (biv_monom 1 1 0*horizontal_embedding B)=horizontal_embedding B"
proof (rule biv_eqI)
  fix i j
  show "biv_coeff (biv_dx (biv_monom 1 1 0*horizontal_embedding B)) i j=
    biv_coeff (horizontal_embedding B) i j"
    by (simp only: biv_dx_coeff horizontal_x_embedding_coeff horizontal_embedding_coeff;
      cases i; simp)
qed

lemma horizontal_coefficient_zero_of_other_x_grade:
  fixes R :: "complex bivariate"
  assumes homogeneous: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight 1 0 u=int a"
    and other: "i\<noteq>a"
  shows "biv_coeff R i j=0"
proof (rule ccontr)
  assume nonzero: "biv_coeff R i j\<noteq>0"
  have support: "(i,j)\<in>biv_support R" using nonzero by (simp add: biv_support_def)
  show False using homogeneous[OF support] other by (simp add: pair_weight_def)
qed

lemma horizontal_scalarfree_face_shape:
  fixes R :: "complex bivariate"
  assumes nonzero: "R\<noteq>0"
    and homogeneous: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight 1 0 u=0"
    and scalar_free: "biv_coeff R 0 0=0"
  shows "\<exists>A::complex poly. A\<noteq>0 \<and> R=biv_monom 1 0 1*horizontal_embedding A"
proof -
  let ?U = "map_poly (\<lambda>p::complex poly. coeff p 0) R"
  have U_coeff: "coeff ?U j=biv_coeff R 0 j" for j
    by (simp add: biv_coeff_def coeff_map_poly)
  have R_embedding: "R=horizontal_embedding ?U"
  proof (rule biv_eqI)
    fix i j
    show "biv_coeff R i j=biv_coeff (horizontal_embedding ?U) i j"
    proof (cases "i=0")
      case True then show ?thesis by (simp add: horizontal_embedding_coeff U_coeff)
    next
      case False
      have zero: "biv_coeff R i j=0"
        by (rule horizontal_coefficient_zero_of_other_x_grade[where a=0, OF _ False])
          (use homogeneous in simp)
      show ?thesis using zero False by (simp add: horizontal_embedding_coeff)
    qed
  qed
  have constant_zero: "coeff ?U 0=0" using scalar_free by (simp add: U_coeff)
  have low_coefficients: "\<forall>k<1. coeff ?U k=0"
    using constant_zero by auto
  have monom_divides: "monom 1 1 dvd ?U"
    by (rule iffD2[OF monom_1_dvd_iff']) (rule low_coefficients)
  have X_divides: "[:0,1:] dvd ?U"
    using monom_divides by (simp only: monom_altdef power_one_right smult_1_left)
  obtain A where factor: "?U=[:0,1:]*A" using X_divides by (auto simp: dvd_def)
  have embedded_factor: "horizontal_embedding ?U=horizontal_embedding ([:0,1:]*A)"
    by (rule arg_cong[OF factor])
  have shape: "R=biv_monom 1 0 1*horizontal_embedding A"
  proof -
    have "R=horizontal_embedding ?U" by (rule R_embedding)
    also have "...=horizontal_embedding ([:0,1:]*A)" by (rule embedded_factor)
    also have "...=biv_monom 1 0 1*horizontal_embedding A"
      by (simp only: horizontal_embedding_mult horizontal_embedding_X)
    finally show ?thesis .
  qed
  have A_nonzero: "A\<noteq>0" using nonzero shape by auto
  show ?thesis using A_nonzero shape by blast
qed

lemma horizontal_mate_face_shape:
  fixes F :: "complex bivariate"
  assumes nonzero: "F\<noteq>0"
    and homogeneous: "\<And>u. u\<in>biv_support F \<Longrightarrow> pair_weight 1 0 u=1"
  shows "\<exists>B::complex poly. B\<noteq>0 \<and> F=biv_monom 1 1 0*horizontal_embedding B"
proof -
  let ?B = "map_poly (\<lambda>p::complex poly. coeff p 1) F"
  have B_coeff: "coeff ?B j=biv_coeff F 1 j" for j by (simp add: biv_coeff_def coeff_map_poly)
  have shape: "F=biv_monom 1 1 0*horizontal_embedding ?B"
  proof (rule biv_eqI)
    fix i j
    show "biv_coeff F i j=biv_coeff (biv_monom 1 1 0*horizontal_embedding ?B) i j"
    proof (cases "i=1")
      case True then show ?thesis by (simp only: horizontal_x_embedding_coeff B_coeff; simp)
    next
      case False
      have zero: "biv_coeff F i j=0"
        by (rule horizontal_coefficient_zero_of_other_x_grade[where a=1, OF _ False])
          (use homogeneous in simp)
      show ?thesis using zero False by (simp only: horizontal_x_embedding_coeff; simp)
    qed
  qed
  have nonzero_B: "?B\<noteq>0" using nonzero shape by auto
  show ?thesis using nonzero_B shape by blast
qed

lemma horizontal_opposite_bases_bracket:
  "biv_poisson (biv_monom 1 0 1*horizontal_embedding A)
      (biv_monom 1 1 0*horizontal_embedding B)=
    horizontal_embedding (pderiv ([:0,1:]*A)*B)"
proof -
  have first: "biv_monom 1 0 1*horizontal_embedding A=horizontal_embedding ([:0,1:]*A)"
    by (simp only: horizontal_embedding_mult horizontal_embedding_X)
  have bracket: "biv_poisson (biv_monom 1 0 1*horizontal_embedding A)
      (biv_monom 1 1 0*horizontal_embedding B)=
    horizontal_embedding (pderiv ([:0,1:]*A))*horizontal_embedding B"
    by (simp only: first biv_poisson_def horizontal_embedding_derivative
      horizontal_embedding_dx_zero horizontal_x_embedding_dx mult_zero_left diff_zero)
  show ?thesis using bracket by (simp only: horizontal_embedding_mult)
qed

lemma horizontal_pair_degrees:
  fixes A B :: "complex poly"
  assumes A: "A\<noteq>0" and B: "B\<noteq>0"
    and bracket: "biv_poisson (biv_monom 1 0 1*horizontal_embedding A)
      (biv_monom 1 1 0*horizontal_embedding B)=1"
  shows "degree A=0 \<and> degree B=0"
proof -
  have embedded: "horizontal_embedding (pderiv ([:0,1:]*A)*B)=horizontal_embedding 1"
    using bracket by (simp only: horizontal_opposite_bases_bracket horizontal_embedding_one)
  have product: "pderiv ([:0,1:]*A)*B=1" by (rule horizontal_embedding_injective[OF embedded])
  have derivative_nonzero: "pderiv ([:0,1:]*A)\<noteq>0" using product by auto
  have product_degree: "degree (pderiv ([:0,1:]*A)*B)=degree (pderiv ([:0,1:]*A))+degree B"
    by (rule degree_mult_eq[OF derivative_nonzero B])
  have degree_sum: "degree (pderiv ([:0,1:]*A))+degree B=0"
    using arg_cong[OF product, of degree] by (simp only: product_degree degree_1)
  have X_nonzero: "([:0,1:]::complex poly)\<noteq>0" by simp
  have X_degree: "degree ([:0,1:]::complex poly)=1" by simp
  have first_degree: "degree ([:0,1:]*A)=1+degree A"
    by (simp only: degree_mult_eq[OF X_nonzero A] X_degree)
  have derivative_degree: "degree (pderiv ([:0,1:]*A))=degree A"
    by (simp only: degree_pderiv first_degree; arith)
  show ?thesis using degree_sum by (simp only: derivative_degree add_is_0)
qed

lemma horizontal_constant_factor_support:
  fixes R :: "complex bivariate" and A :: "complex poly"
  assumes A: "A\<noteq>0" and shape: "R=biv_monom 1 0 1*horizontal_embedding A"
    and degree: "degree A=0"
  shows "biv_support R={(0,1)}"
proof -
  have constant_form: "A=[:coeff A 0:]" using degree by (metis degree_eq_zeroE coeff_pCons_0)
  have coefficient: "coeff A 0\<noteq>0"
  proof
    assume zero_coefficient: "coeff A 0=0"
    have zero_A: "A=0" by (rule trans[OF constant_form]) (simp add: zero_coefficient)
    show False using A zero_A by contradiction
  qed
  have embedding_form: "horizontal_embedding A=horizontal_embedding [:coeff A 0:]"
    by (rule arg_cong[OF constant_form])
  have evaluation: "horizontal_embedding A=biv_monom (coeff A 0) 0 0"
    using embedding_form by (simp only: horizontal_embedding_const)
  have monomial: "R=biv_monom (coeff A 0) 0 1"
    by (simp only: shape evaluation biv_mult_monom; simp)
  show ?thesis using coefficient by (simp add: monomial weighted_support_monom)
qed

lemma horizontal_nonmonomial_face_excludes_bracket_one:
  fixes R F :: "complex bivariate" and ell :: nat
  assumes positive: "0<ell" and primitive: "coprime ell 0"
    and R_homogeneous: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight (int ell) 0 u=0"
    and F_homogeneous: "\<And>u. u\<in>biv_support F \<Longrightarrow> pair_weight (int ell) 0 u=int ell"
    and scalar_free: "biv_coeff R 0 0=0"
    and nonmonomial: "1<card(biv_support R)"
  shows "biv_poisson R F\<noteq>1"
proof
  assume bracket: "biv_poisson R F=1"
  have ell_one: "ell=1" using primitive by simp
  have R_homogeneous_one: "pair_weight 1 0 u=0" if "u\<in>biv_support R" for u
    using R_homogeneous[OF that] ell_one by simp
  have F_homogeneous_one: "pair_weight 1 0 u=1" if "u\<in>biv_support F" for u
    using F_homogeneous[OF that] ell_one by simp
  have R_nonzero: "R\<noteq>0" and F_nonzero: "F\<noteq>0"
    using bracket by (auto simp: biv_poisson_def)
  obtain A where A: "A\<noteq>0" and R_shape: "R=biv_monom 1 0 1*horizontal_embedding A"
    using horizontal_scalarfree_face_shape[OF R_nonzero R_homogeneous_one scalar_free] by blast
  obtain B where B: "B\<noteq>0" and F_shape: "F=biv_monom 1 1 0*horizontal_embedding B"
    using horizontal_mate_face_shape[OF F_nonzero F_homogeneous_one] by blast
  have normalized_bracket: "biv_poisson (biv_monom 1 0 1*horizontal_embedding A)
      (biv_monom 1 1 0*horizontal_embedding B)=1" using bracket by (simp only: R_shape F_shape)
  have A_degree: "degree A=0" using horizontal_pair_degrees[OF A B normalized_bracket] by blast
  have support: "biv_support R={(0,1)}"
    by (rule horizontal_constant_factor_support[OF A R_shape A_degree])
  show False using nonmonomial by (simp add: support)
qed

section \<open>Crossing Base Lattice\<close>

lemma crossing_weight_lattice:
  fixes rho s a b i j::nat
  assumes s: "0<s" and rho: "0<rho" and coprime: "coprime rho s" and ai: "a\<le>i"
    and weight: "int rho*int i-int s*int j=int rho*int a-int s*int b"
  shows "\<exists>t::nat. i=a+s*t \<and> j=b+rho*t"
proof -
  have equation: "int rho*(int i-int a)=int s*(int j-int b)"
    using weight by (simp add: algebra_simps; arith)
  have bj: "b\<le>j"
  proof (rule ccontr)
    assume "\<not>b\<le>j"
    then have negative: "int j-int b<0" by simp
    have positive: "0<int s" using s by simp
    have right: "int s*(int j-int b)<0" by (rule mult_pos_neg[OF positive negative])
    have left: "0\<le>int rho*(int i-int a)" using ai by (intro mult_nonneg_nonneg) auto
    show False using left right equation by arith
  qed
  have natural: "rho*(i-a)=s*(j-b)"
  proof -
    have "int(rho*(i-a))=int(s*(j-b))"
      using equation ai bj by (simp add: of_nat_diff)
    then show ?thesis by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
  qed
  have divides: "s dvd rho*(i-a)" using natural by simp
  have relatively_prime: "coprime s rho" using coprime by (simp add: coprime_commute)
  have "s dvd i-a" using divides relatively_prime by (simp add: coprime_dvd_mult_right_iff)
  then obtain t where t: "i-a=s*t" by (auto simp: dvd_def)
  have first: "i=a+s*t" using t ai by arith
  have product: "s*(rho*t)=s*(j-b)" using natural by (simp add: t mult_ac)
  have second_difference: "rho*t=j-b" using product s by simp
  have second: "j=b+rho*t" using second_difference bj by arith
  show ?thesis using first second by blast
qed

lemma crossing_support_lattice:
  fixes R::"complex bivariate" and rho s a b::nat and m::int
  assumes s: "0<s" and direction: "s<rho" and coprime: "coprime rho s"
    and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=m"
    and base: "(a,b)\<in>biv_support R" and minimal: "\<And>d. d\<in>biv_support R \<Longrightarrow> a\<le>fst d"
  shows "\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)"
proof (intro ballI)
  fix d assume d: "d\<in>biv_support R"
  have rho: "0<rho" using s direction by arith
  have ai: "a\<le>fst d" by (rule minimal[OF d])
  have weight: "int rho*int(fst d)-int s*int(snd d)=int rho*int a-int s*int b"
    using homogeneous[OF d] homogeneous[OF base] by (simp add: pair_weight_def mult.commute)
  obtain t where first: "fst d=a+s*t" and second: "snd d=b+rho*t"
    using crossing_weight_lattice[OF s rho coprime ai weight] by blast
  show "\<exists>t::nat. d=(a+s*t,b+rho*t)" using first second by (auto simp: prod_eq_iff)
qed

lemma crossing_base_support_ray:
  fixes R::"complex bivariate" and rho s::nat and m::int
  assumes s: "0<s" and direction: "s<rho" and coprime: "coprime rho s"
    and nonzero: "R\<noteq>0"
    and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=m"
  shows "\<exists>a b::nat. (a,b)\<in>biv_support R \<and>
    (\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t))"
proof -
  let ?S = "biv_support R"
  have finite: "finite (fst ` ?S)" by simp
  have nonempty: "fst ` ?S\<noteq>{}" using nonzero by auto
  have attained: "Min (fst ` ?S)\<in>fst ` ?S" by (rule Min_in[OF finite nonempty])
  obtain d where d: "d\<in>?S" and first: "fst d=Min (fst ` ?S)" using attained by auto
  have minimal: "\<And>u. u\<in>?S \<Longrightarrow> fst d\<le>fst u"
    unfolding first by (rule Min_le[OF finite]) auto
  have base: "(fst d,snd d)\<in>?S"
  proof -
    have eta: "(fst d,snd d)=d" by (cases d) simp
    show ?thesis by (simp only: eta; rule d)
  qed
  have ray: "\<forall>u\<in>?S. \<exists>t::nat. u=(fst d+s*t,snd d+rho*t)"
    by (rule crossing_support_lattice[OF s direction coprime homogeneous base minimal])
  show ?thesis by (intro exI[of _ "fst d"] exI[of _ "snd d"]) (use d ray in auto)
qed

section \<open>Crossing Base Shape\<close>

definition biv_univariate_eval :: "complex poly \<Rightarrow> complex bivariate \<Rightarrow> complex bivariate" where
  "biv_univariate_eval A W=poly (map_poly (\<lambda>c. [:[:c:]:]) A) W"

lemma biv_univariate_eval_hom:
  "coefficient_hom (\<lambda>A. biv_univariate_eval A W)"
proof -
  have coeff_hom: "coefficient_hom (\<lambda>c::complex. [:[:c:]:])"
    by (simp add: coefficient_hom_def one_pCons)
  have "coefficient_hom ((\<lambda>p. poly p W) \<circ> map_poly (\<lambda>c::complex. [:[:c:]:]))"
    by (rule coefficient_hom_comp[OF coefficient_hom_poly_eval coefficient_hom_map_poly[OF coeff_hom]])
  then show ?thesis by (simp add: biv_univariate_eval_def[abs_def] comp_def)
qed

lemma biv_univariate_eval_monom:
  "biv_univariate_eval (monom c t) W=biv_monom c 0 0*W^t"
  by (simp add: biv_univariate_eval_def map_poly_monom poly_monom biv_monom_def monom_0)

lemma biv_univariate_eval_const [simp]:
  "biv_univariate_eval [:c:] W=biv_monom c 0 0"
  using biv_univariate_eval_monom[of c 0 W] by (simp add: monom_0)

lemma biv_univariate_eval_sum:
  "biv_univariate_eval (\<Sum>u\<in>S. f u) W=(\<Sum>u\<in>S. biv_univariate_eval (f u) W)"
  by (rule coefficient_hom_sum[OF biv_univariate_eval_hom])

lemma crossing_base_monomial:
  "biv_monom 1 a b*(biv_monom c 0 0*(biv_monom 1 s rho)^t)=biv_monom c (a+s*t) (b+rho*t)"
  by (simp add: biv_monom_def monom_power mult_monom algebra_simps)

lemma crossing_base_shape_with_occupied_base:
  fixes R::"complex bivariate" and rho s::nat and m::int
  assumes s: "0<s" and direction: "s<rho" and coprime: "coprime rho s"
    and nonzero: "R\<noteq>0"
    and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=m"
  shows "\<exists>a b::nat. \<exists>r::complex poly. coeff r 0\<noteq>0 \<and> (a,b)\<in>biv_support R \<and>
    (\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)) \<and>
    R=biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho)"
proof -
  obtain a b where base: "(a,b)\<in>biv_support R"
    and ray: "\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)"
    using crossing_base_support_ray[OF s direction coprime nonzero homogeneous] by blast
  let ?S = "biv_support R"
  let ?tau = "\<lambda>d. SOME t::nat. d=(a+s*t,b+rho*t)"
  have tau: "\<And>d. d\<in>?S \<Longrightarrow> d=(a+s*?tau d,b+rho*?tau d)"
    by (rule someI_ex) (use ray in blast)
  let ?r = "\<Sum>d\<in>?S. monom (biv_coeff R (fst d) (snd d)) (?tau d)"
  have tau_base: "?tau (a,b)=0"
  proof -
    have "a=a+s*?tau (a,b)" using arg_cong[OF tau[OF base], where f=fst] by simp
    then have "s*?tau (a,b)=0" by arith
    then show ?thesis using s by simp
  qed
  have tau_zero: "\<And>d. d\<in>?S \<Longrightarrow> ?tau d=0 \<Longrightarrow> d=(a,b)"
  proof -
    fix d assume d: "d\<in>?S" and zero: "?tau d=0"
    show "d=(a,b)" using tau[OF d] by (simp only: zero; simp)
  qed
  have coeff0: "coeff ?r 0=biv_coeff R a b"
  proof -
    have pointwise: "\<And>d. d\<in>?S \<Longrightarrow>
      coeff (monom (biv_coeff R (fst d) (snd d)) (?tau d)) 0=
      (if d=(a,b) then biv_coeff R a b else 0)"
    proof -
      fix d assume d: "d\<in>?S"
      show "coeff (monom (biv_coeff R (fst d) (snd d)) (?tau d)) 0=
        (if d=(a,b) then biv_coeff R a b else 0)"
      proof (cases "d=(a,b)")
        case True
        show ?thesis by (simp only: True tau_base; simp add: coeff_monom)
      next
        case False
        have nonzero: "?tau d\<noteq>0" using tau_zero[OF d] False by blast
        show ?thesis using nonzero False by (simp add: coeff_monom)
      qed
    qed
    have "(\<Sum>d\<in>?S. coeff (monom (biv_coeff R (fst d) (snd d)) (?tau d)) 0)=
      (\<Sum>d\<in>?S. if d=(a,b) then biv_coeff R a b else 0)"
      by (rule sum.cong) (use pointwise in auto)
    also have "\<dots>=biv_coeff R a b"
      by (simp only: sum.delta[OF finite_biv_support] base if_True)
    finally have "(\<Sum>d\<in>?S. coeff (monom (biv_coeff R (fst d) (snd d)) (?tau d)) 0)=biv_coeff R a b" .
    then show ?thesis by (simp add: coeff_sum)
  qed
  have base_nonzero: "biv_coeff R a b\<noteq>0" using base by (simp add: biv_support_def)
  have coeff_ne: "coeff ?r 0\<noteq>0" using base_nonzero by (simp only: coeff0; simp)
  have reconstruction: "R=(\<Sum>d\<in>?S. biv_monom (biv_coeff R (fst d) (snd d)) (fst d) (snd d))"
    using biv_reconstruct[of R] by simp
  have shape: "R=biv_monom 1 a b*biv_univariate_eval ?r (biv_monom 1 s rho)"
  proof -
    have terms: "\<And>d. d\<in>?S \<Longrightarrow>
      biv_monom (biv_coeff R (fst d) (snd d)) (fst d) (snd d)=
      biv_monom 1 a b*biv_univariate_eval (monom (biv_coeff R (fst d) (snd d)) (?tau d)) (biv_monom 1 s rho)"
    proof -
      fix d assume d: "d\<in>?S"
      have pair: "d=(a+s*?tau d,b+rho*?tau d)" by (rule tau[OF d])
      have first: "fst d=a+s*?tau d" using arg_cong[OF pair, of fst] by simp
      have second: "snd d=b+rho*?tau d" using arg_cong[OF pair, of snd] by simp
      show "biv_monom (biv_coeff R (fst d) (snd d)) (fst d) (snd d)=
        biv_monom 1 a b*biv_univariate_eval (monom (biv_coeff R (fst d) (snd d)) (?tau d)) (biv_monom 1 s rho)"
        by (simp only: biv_univariate_eval_monom crossing_base_monomial first second)
    qed
    have "R=(\<Sum>d\<in>?S. biv_monom 1 a b*biv_univariate_eval (monom (biv_coeff R (fst d) (snd d)) (?tau d)) (biv_monom 1 s rho))"
      using reconstruction by (intro trans[OF reconstruction] sum.cong) (use terms in auto)
    also have "\<dots>=biv_monom 1 a b*biv_univariate_eval ?r (biv_monom 1 s rho)"
      by (simp add: biv_univariate_eval_sum sum_distrib_left)
    finally show ?thesis .
  qed
  show ?thesis by (intro exI[of _ a] exI[of _ b] exI[of _ ?r]) (use coeff_ne base ray shape in auto)
qed

lemma crossing_base_shape:
  fixes R::"complex bivariate" and rho s::nat and m::int
  assumes s: "0<s" and direction: "s<rho" and coprime: "coprime rho s"
    and nonzero: "R\<noteq>0"
    and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=m"
  shows "\<exists>a b::nat. \<exists>r::complex poly. coeff r 0\<noteq>0 \<and>
    (\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)) \<and>
    R=biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho)"
  using crossing_base_shape_with_occupied_base[OF s direction coprime nonzero homogeneous] by blast

lemma biv_univariate_eval_mult:
  "biv_univariate_eval (A*B) W=biv_univariate_eval A W*biv_univariate_eval B W"
  using biv_univariate_eval_hom[of W] by (simp add: coefficient_hom_def one_pCons)

lemma biv_univariate_eval_smult:
  "biv_univariate_eval (smult c A) W=biv_monom c 0 0*biv_univariate_eval A W"
proof -
  have scalar_product: "[:c:]*A=smult c A" by simp
  show ?thesis using biv_univariate_eval_mult[where A="[:c:]" and B=A and W=W]
    by (simp only: scalar_product biv_univariate_eval_const)
qed

lemma crossing_base_normalized_shape:
  fixes R::"complex bivariate" and rho s::nat and m::int
  assumes s: "0<s" and direction: "s<rho" and coprime: "coprime rho s"
    and nonzero: "R\<noteq>0"
    and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=m"
  shows "\<exists>a b::nat. \<exists>c::complex. \<exists>r::complex poly. c\<noteq>0 \<and> coeff r 0=1 \<and>
    (\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)) \<and>
    R=biv_monom c 0 0*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))"
proof -
  obtain a b r where coeff: "coeff r 0\<noteq>0"
    and ray: "\<forall>d\<in>biv_support R. \<exists>t::nat. d=(a+s*t,b+rho*t)"
    and shape: "R=biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho)"
    using crossing_base_shape[OF s direction coprime nonzero homogeneous] by blast
  let ?c = "coeff r 0"
  let ?rn = "[:inverse ?c:]*r"
  have normalized: "coeff ?rn 0=1" using coeff by (simp add: coeff_mult)
  have scalar: "biv_monom ?c 0 0*biv_monom (inverse ?c) 0 0=1"
    using coeff by (simp add: biv_mult_monom biv_monom_def monom_0 one_pCons)
  have normalized_eval: "biv_univariate_eval ?rn (biv_monom 1 s rho)=
    biv_monom (inverse ?c) 0 0*biv_univariate_eval r (biv_monom 1 s rho)"
    by (simp only: biv_univariate_eval_mult biv_univariate_eval_const)
  have normalized_shape:
    "R=biv_monom ?c 0 0*(biv_monom 1 a b*biv_univariate_eval ?rn (biv_monom 1 s rho))"
  proof -
    have "R=biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho)" by (rule shape)
    also have "\<dots>=(biv_monom ?c 0 0*biv_monom (inverse ?c) 0 0)*
      (biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))"
      by (simp only: scalar; simp)
    also have "\<dots>=biv_monom ?c 0 0*(biv_monom 1 a b*
      (biv_monom (inverse ?c) 0 0*biv_univariate_eval r (biv_monom 1 s rho)))"
      by (simp only: mult_ac)
    finally show ?thesis by (simp only: normalized_eval)
  qed
  show ?thesis by (intro exI[of _ a] exI[of _ b] exI[of _ ?c] exI[of _ ?rn])
    (use coeff normalized ray normalized_shape in auto)
qed

section \<open>Crossing Substitution Derivatives\<close>

lemma biv_univariate_eval_pCons:
  "biv_univariate_eval (pCons c A) W=biv_monom c 0 0+W*biv_univariate_eval A W"
  by (simp add: biv_univariate_eval_def map_poly_pCons poly_pCons biv_monom_def monom_0)
lemma biv_univariate_eval_add:
  "biv_univariate_eval (A+B) W=biv_univariate_eval A W+biv_univariate_eval B W"
  using biv_univariate_eval_hom[of W] by (simp add: coefficient_hom_def)
lemma biv_univariate_eval_zero [simp]: "biv_univariate_eval 0 W=0"
  by (simp add: biv_univariate_eval_def)
lemma crossing_dx_add:
  "biv_dx (p+q)=biv_dx p+biv_dx q"
  by (rule biv_eqI) (simp add: biv_dx_coeff algebra_simps)
lemma crossing_dy_add:
  "biv_dy (p+q)=biv_dy p+biv_dy q"
  by (rule biv_eqI) (simp add: biv_dy_coeff algebra_simps)

lemma pderiv_polynomial_substitution:
  "biv_deriv is_y (biv_univariate_eval A W)=biv_univariate_eval (pderiv A) W*biv_deriv is_y W"
proof (cases is_y)
  case False
  have "biv_dx (biv_univariate_eval A W)=biv_univariate_eval (pderiv A) W*biv_dx W"
    by (induction A) (simp_all add: biv_univariate_eval_pCons pderiv_pCons biv_univariate_eval_add
      crossing_dx_add biv_dx_mult biv_monom_def monom_0 algebra_simps)
  then show ?thesis by (simp add: False biv_deriv_def)
next
  case True
  have "biv_dy (biv_univariate_eval A W)=biv_univariate_eval (pderiv A) W*biv_dy W"
    by (induction A) (simp_all add: biv_univariate_eval_pCons pderiv_pCons biv_univariate_eval_add
      crossing_dy_add biv_dy_mult biv_monom_def monom_0 algebra_simps)
  then show ?thesis by (simp add: True biv_deriv_def)
qed

lemma crossing_euler_x_monomial:
  "biv_monom 1 1 0*biv_dx (biv_monom 1 a b)=biv_monom (of_nat a) 0 0*biv_monom 1 a b"
  by (cases a) (simp_all add: biv_dx_monom biv_mult_monom)
lemma crossing_euler_y_monomial:
  "biv_monom 1 0 1*biv_dy (biv_monom 1 a b)=biv_monom (of_nat b) 0 0*biv_monom 1 a b"
  by (cases b) (simp_all add: biv_dy_monom biv_mult_monom)

lemma euler_crossing_x:
  "biv_monom 1 1 0*biv_dx (biv_monom 1 a b*biv_univariate_eval A (biv_monom 1 s rho))=
    biv_monom 1 a b*(biv_monom (of_nat a) 0 0*biv_univariate_eval A (biv_monom 1 s rho)+
      biv_monom (of_nat s) 0 0*biv_monom 1 s rho*biv_univariate_eval (pderiv A) (biv_monom 1 s rho))"
proof -
  have chain: "biv_dx (biv_univariate_eval A (biv_monom 1 s rho))=
    biv_univariate_eval (pderiv A) (biv_monom 1 s rho)*biv_dx (biv_monom 1 s rho)"
    using pderiv_polynomial_substitution[of False A "biv_monom 1 s rho"]
      by (simp add: biv_deriv_def)
  have distributed: "biv_monom 1 1 0*biv_dx (biv_monom 1 a b*biv_univariate_eval A (biv_monom 1 s rho))=
    (biv_monom 1 1 0*biv_dx (biv_monom 1 a b))*biv_univariate_eval A (biv_monom 1 s rho)+
    biv_monom 1 a b*((biv_monom 1 1 0*biv_dx (biv_monom 1 s rho))*biv_univariate_eval (pderiv A) (biv_monom 1 s rho))"
    by (simp only: biv_dx_mult chain; simp only: algebra_simps)
  show ?thesis by (simp only: distributed crossing_euler_x_monomial; simp only: algebra_simps)
qed

lemma euler_crossing_y:
  "biv_monom 1 0 1*biv_dy (biv_monom 1 a b*biv_univariate_eval A (biv_monom 1 s rho))=
    biv_monom 1 a b*(biv_monom (of_nat b) 0 0*biv_univariate_eval A (biv_monom 1 s rho)+
      biv_monom (of_nat rho) 0 0*biv_monom 1 s rho*biv_univariate_eval (pderiv A) (biv_monom 1 s rho))"
proof -
  have chain: "biv_dy (biv_univariate_eval A (biv_monom 1 s rho))=
    biv_univariate_eval (pderiv A) (biv_monom 1 s rho)*biv_dy (biv_monom 1 s rho)"
    using pderiv_polynomial_substitution[of True A "biv_monom 1 s rho"] by (simp add: biv_deriv_def)
  have distributed: "biv_monom 1 0 1*biv_dy (biv_monom 1 a b*biv_univariate_eval A (biv_monom 1 s rho))=
    (biv_monom 1 0 1*biv_dy (biv_monom 1 a b))*biv_univariate_eval A (biv_monom 1 s rho)+
    biv_monom 1 a b*((biv_monom 1 0 1*biv_dy (biv_monom 1 s rho))*biv_univariate_eval (pderiv A) (biv_monom 1 s rho))"
    by (simp only: biv_dy_mult chain; simp only: algebra_simps)
  show ?thesis by (simp only: distributed crossing_euler_y_monomial; simp only: algebra_simps)
qed

lemma crossing_substitution_coefficient:
  assumes ell: "0<ell"
  shows "biv_coeff (biv_univariate_eval A (biv_monom 1 d ell)) (d*t) (ell*t)=coeff A t"
proof -
  have reconstruction: "A=(\<Sum>n\<le>degree A. monom (coeff A n) n)"
    using poly_as_sum_of_monoms[of A] by simp
  have evaluated: "biv_univariate_eval A (biv_monom 1 d ell)=
    (\<Sum>n\<le>degree A. biv_monom (coeff A n) (d*n) (ell*n))"
  proof -
    have "biv_univariate_eval A (biv_monom 1 d ell)=
      biv_univariate_eval (\<Sum>n\<le>degree A. monom (coeff A n) n) (biv_monom 1 d ell)"
      by (simp only: poly_as_sum_of_monoms)
    also have "\<dots>=(\<Sum>n\<le>degree A. biv_monom (coeff A n) (d*n) (ell*n))"
      by (simp add: biv_univariate_eval_sum biv_univariate_eval_monom biv_monom_def monom_power
          mult_monom)
    finally show ?thesis .
  qed
  have indices: "\<And>n. (d*t=d*n \<and> ell*t=ell*n) \<longleftrightarrow> t=n" using ell by auto
  have coefficient_sum: "biv_coeff (biv_univariate_eval A (biv_monom 1 d ell)) (d*t) (ell*t)=
    (\<Sum>n\<le>degree A. if t=n then coeff A n else 0)"
    by (simp only: evaluated biv_coeff_sum biv_coeff_monom indices)
  have delta: "(\<Sum>n\<le>degree A. if t=n then coeff A n else 0)=
    (if t\<le>degree A then coeff A t else 0)"
    by (simp only: sum.delta'[OF finite_atMost] atMost_iff)
  show ?thesis
  proof (cases "t\<le>degree A")
    case True
    show ?thesis by (simp only: coefficient_sum delta True if_True)
  next
    case False
    have zero: "coeff A t=0" by (rule coeff_eq_0) (use False in arith)
    show ?thesis by (simp only: coefficient_sum delta False if_False zero)
  qed
qed

lemma crossing_substitution_injective:
  assumes ell: "0<ell"
    and equal: "biv_univariate_eval A (biv_monom 1 d ell)=biv_univariate_eval B (biv_monom 1 d ell)"
  shows "A=B"
proof (rule poly_eqI)
  fix t
  have "biv_coeff (biv_univariate_eval A (biv_monom 1 d ell)) (d*t) (ell*t)=
    biv_coeff (biv_univariate_eval B (biv_monom 1 d ell)) (d*t) (ell*t)"
    by (simp only: equal)
  then show "coeff A t=coeff B t" by (simp add: crossing_substitution_coefficient[OF ell])
qed

section \<open>Strict Crossing Face Shapes\<close>

lemma poisson_eq_one_forces_opposite_generator_terms:
  fixes p q::"complex bivariate"
  assumes ell: "0<ell"
    and homogeneous: "\<And>u. u\<in>biv_support p \<Longrightarrow> pair_weight (int ell) (-int d) u=-int d"
    and bracket: "biv_poisson p q=1"
  shows "(0,1)\<in>biv_support p \<and> (1,0)\<in>biv_support q"
proof -
  have not_x: "(1,0)\<notin>biv_support p"
  proof
    assume member: "(1,0)\<in>biv_support p"
    have weight: "int ell= -int d" using homogeneous[OF member] by (simp add: pair_weight_def)
    have "0<int ell" using ell by simp
    moreover have "0\<le>int d" by simp
    ultimately show False using weight by arith
  qed
  have zero_x: "biv_coeff p 1 0=0" using not_x by (simp add: biv_support_def)
  have coeff: "biv_coeff (biv_poisson p q) 0 0=1" using bracket by (simp add: biv_coeff_def)
  have product: "biv_coeff p 0 1*biv_coeff q 1 0=1"
    using coeff by (simp only: poisson_coeff_zero zero_x; simp)
  have y: "biv_coeff p 0 1\<noteq>0" using product by auto
  have x: "biv_coeff q 1 0\<noteq>0" using product by auto
  show ?thesis using y x by (simp add: biv_support_def)
qed

lemma strict_crossing_opposite_generator_face_shapes:
  fixes R F::"complex bivariate" and d ell::nat
  assumes d: "0<d" and direction: "d<ell" and coprime: "coprime ell d"
    and rhom: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight (int ell) (-int d) u=-int d"
    and fhom: "\<And>u. u\<in>biv_support F \<Longrightarrow> pair_weight (int ell) (-int d) u=int ell"
    and bracket: "biv_poisson R F=1"
  shows "\<exists>c e::complex. \<exists>A B::complex poly.
    c\<noteq>0 \<and> e\<noteq>0 \<and> coeff A 0=1 \<and> coeff B 0=1 \<and>
    R=biv_monom c 0 0*(biv_monom 1 0 1*biv_univariate_eval A (biv_monom 1 d ell)) \<and>
    F=biv_monom e 0 0*(biv_monom 1 1 0*biv_univariate_eval B (biv_monom 1 d ell))"
proof -
  have ell: "0<ell" using d direction by arith
  have bases: "(0,1)\<in>biv_support R \<and> (1,0)\<in>biv_support F"
    by (rule poisson_eq_one_forces_opposite_generator_terms[OF ell rhom bracket])
  have rn: "R\<noteq>0" and fn: "F\<noteq>0" using bases by auto
  obtain a b c A where c: "c\<noteq>0" and A: "coeff A 0=1"
    and rray: "\<forall>u\<in>biv_support R. \<exists>t::nat. u=(a+d*t,b+ell*t)"
    and rshape: "R=biv_monom c 0 0*(biv_monom 1 a b*biv_univariate_eval A (biv_monom 1 d ell))"
    using crossing_base_normalized_shape[OF d direction coprime rn rhom] by blast
  obtain a' b' e B where e: "e\<noteq>0" and B: "coeff B 0=1"
    and fray: "\<forall>u\<in>biv_support F. \<exists>t::nat. u=(a'+d*t,b'+ell*t)"
    and fshape: "F=biv_monom e 0 0*(biv_monom 1 a' b'*biv_univariate_eval B (biv_monom 1 d ell))"
    using crossing_base_normalized_shape[OF d direction coprime fn fhom] by blast
  obtain t where t: "(0,1)=(a+d*t,b+ell*t)" using rray bases by blast
  have dt: "d*t=0" using t by (simp add: prod_eq_iff)
  have tz: "t=0" using dt d by simp
  have a: "a=0" and b: "b=1" using t tz by auto
  obtain t' where t': "(1,0)=(a'+d*t',b'+ell*t')" using fray bases by blast
  have et: "ell*t'=0" using t' by (simp add: prod_eq_iff)
  have tz': "t'=0" using et ell by simp
  have a': "a'=1" and b': "b'=0" using t' tz' by auto
  show ?thesis by (intro exI[of _ c] exI[of _ e] exI[of _ A] exI[of _ B])
    (use c e A B rshape fshape in \<open>simp add: a b a' b'\<close>)
qed

section \<open>Opposite Crossing Bases\<close>

lemma crossing_inner_unit:
  "[:1:] = (1::complex poly)"
  by (simp add: one_pCons)

lemma biv_univariate_eval_euler:
  "biv_univariate_eval (euler A) W=W*biv_univariate_eval (pderiv A) W"
  by (simp add: euler_def biv_univariate_eval_mult biv_univariate_eval_monom biv_monom_def monom_0
      one_pCons smult_1_left; simp only: crossing_inner_unit smult_1_left)

lemma xy_mul_poisson:
  "(X*Y)*biv_poisson R F=(Y*biv_dy R)*(X*biv_dx F)-(X*biv_dx R)*(Y*biv_dy F)"
  by (simp add: biv_poisson_def algebra_simps)

lemma poisson_opposite_crossing_bases_formula:
  fixes A B::"complex poly" and d ell::nat
  defines "W\<equiv>biv_monom 1 d ell"
  shows "biv_poisson (biv_monom 1 0 1*biv_univariate_eval A W)
    (biv_monom 1 1 0*biv_univariate_eval B W)=
    biv_univariate_eval (A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B) W"
proof -
  let ?X = "biv_monom 1 1 0::complex bivariate"
  let ?Y = "biv_monom 1 0 1::complex bivariate"
  let ?U = "biv_univariate_eval A W" let ?V = "biv_univariate_eval B W"
  let ?U' = "biv_univariate_eval (pderiv A) W" let ?V' = "biv_univariate_eval (pderiv B) W"
  let ?D = "biv_monom (of_nat d) 0 0::complex bivariate"
  let ?E = "biv_monom (of_nat ell) 0 0::complex bivariate"
  have rx: "?X*biv_dx (?Y*?U)=?Y*(?D*W*?U')"
    using euler_crossing_x[of 0 1 A d ell] by (simp add: W_def)
  have ry: "?Y*biv_dy (?Y*?U)=?Y*(?U+?E*W*?U')"
    using euler_crossing_y[of 0 1 A d ell]
      by (simp add: W_def biv_monom_def monom_0 one_pCons smult_1_left;
          simp only: crossing_inner_unit smult_1_left)
  have fx: "?X*biv_dx (?X*?V)=?X*(?V+?D*W*?V')"
    using euler_crossing_x[of 1 0 B d ell]
      by (simp add: W_def biv_monom_def monom_0 one_pCons smult_1_left;
          simp only: crossing_inner_unit smult_1_left)
  have fy: "?Y*biv_dy (?X*?V)=?X*(?E*W*?V')"
    using euler_crossing_y[of 1 0 B d ell] by (simp add: W_def)
  have scaled: "(?X*?Y)*biv_poisson (?Y*?U) (?X*?V)=
    (?X*?Y)*(?U*?V+?D*W*?U*?V'+?E*W*?U'*?V)"
    by (simp only: xy_mul_poisson ry fx rx fy) (simp add: algebra_simps)
  have evaluated: "biv_univariate_eval (A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B) W=
    ?U*?V+?D*W*?U*?V'+?E*W*?U'*?V"
    by (simp add: biv_univariate_eval_add biv_univariate_eval_mult biv_univariate_eval_smult
        biv_univariate_eval_euler algebra_simps)
  have nonzero: "?X*?Y\<noteq>0" by simp
  have "(?X*?Y)*biv_poisson (?Y*?U) (?X*?V)=
    (?X*?Y)*biv_univariate_eval (A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B) W"
    using scaled evaluated by simp
  then show ?thesis using nonzero by simp
qed

lemma poisson_opposite_crossing_bases_eq_one_forces_degree_zero:
  fixes A B::"complex poly" and d ell::nat
  assumes ell: "0<ell" and A: "A\<noteq>0" and B: "B\<noteq>0"
    and bracket: "biv_poisson (biv_monom 1 0 1*biv_univariate_eval A (biv_monom 1 d ell))
      (biv_monom 1 1 0*biv_univariate_eval B (biv_monom 1 d ell))=1"
  shows "degree A=0 \<and> degree B=0"
proof -
  let ?H = "A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B"
  have evaluated:
    "biv_univariate_eval ?H (biv_monom 1 d ell)=biv_univariate_eval [:1:] (biv_monom 1 d ell)"
    using poisson_opposite_crossing_bases_formula[where A=A and B=B and d=d and ell=ell] bracket
    by (simp add: biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
        smult_1_left)
  have equation: "?H=[:1:]" by (rule crossing_substitution_injective[OF ell evaluated])
  show ?thesis
    by (rule weightedFaceEuler_eq_constant_forces_degree_zero[where A=A and B=B and d=d and ell=ell and c=1, OF A B])
       (use equation in simp)
qed

section \<open>Crossing Poisson Scalar\<close>

lemma biv_univariate_eval_diff:
 "biv_univariate_eval(A-B) W=biv_univariate_eval A W-biv_univariate_eval B W"
proof -
 have addition: "biv_univariate_eval (A-B) W+biv_univariate_eval B W=biv_univariate_eval A W"
  using biv_univariate_eval_add[where A="A-B" and B=B and W=W]
  by (simp only: diff_add_cancel)
 show ?thesis by (simp only: eq_diff_eq) (rule addition)
qed

lemma crossing_poisson_formula:
 fixes p f::"complex poly" and a b s rho::nat
 defines "W\<equiv>biv_monom 1 s rho"
 shows "biv_monom 1 1 1*biv_poisson
 (biv_monom 1 a b*biv_univariate_eval p W)
 (biv_monom 1 1 1*biv_univariate_eval f W)=
 biv_monom 1 a b*biv_monom 1 1 1*
 ((biv_monom (of_nat rho- of_nat s) 0 0)*W*biv_univariate_eval f W*biv_univariate_eval(pderiv p) W-
 ((biv_monom (of_nat a- of_nat b) 0 0)*biv_univariate_eval f W+
 biv_monom (of_nat rho* of_nat a- of_nat s* of_nat b) 0 0*W*biv_univariate_eval(pderiv f) W)*biv_univariate_eval p W)"
proof -
 let ?X = "biv_monom 1 1 0::complex bivariate"
 let ?Y = "biv_monom 1 0 1::complex bivariate"
 let ?A = "biv_monom 1 a b::complex bivariate"
 let ?B = "biv_monom 1 1 1::complex bivariate"
 let ?U = "biv_univariate_eval p W" let ?V = "biv_univariate_eval f W"
 let ?U' = "biv_univariate_eval(pderiv p) W" let ?V' = "biv_univariate_eval(pderiv f) W"
 have xy: "?X*?Y=?B" by (simp add: biv_mult_monom)
 have rx: "?X*biv_dx(?A*?U)=?A*(biv_monom(of_nat a) 0 0*?U+biv_monom(of_nat s) 0 0*W*?U')"
  using euler_crossing_x[of a b p s rho] by (simp only: W_def)
 have ry: "?Y*biv_dy(?A*?U)=?A*(biv_monom(of_nat b) 0 0*?U+biv_monom(of_nat rho) 0 0*W*?U')"
  using euler_crossing_y[of a b p s rho] by (simp only: W_def)
 have fx: "?X*biv_dx(?B*?V)=?B*(?V+biv_monom(of_nat s) 0 0*W*?V')"
  using euler_crossing_x[of 1 1 f s rho]
  by (simp add: W_def biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
      smult_1_left)
 have fy: "?Y*biv_dy(?B*?V)=?B*(?V+biv_monom(of_nat rho) 0 0*W*?V')"
  using euler_crossing_y[of 1 1 f s rho]
  by (simp add: W_def biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
      smult_1_left)
 have scaled: "?B*biv_poisson(?A*?U)(?B*?V)=
 (?A*(biv_monom(of_nat b) 0 0*?U+biv_monom(of_nat rho) 0 0*W*?U'))*
 (?B*(?V+biv_monom(of_nat s) 0 0*W*?V'))-
 (?A*(biv_monom(of_nat a) 0 0*?U+biv_monom(of_nat s) 0 0*W*?U'))*
 (?B*(?V+biv_monom(of_nat rho) 0 0*W*?V'))"
  using xy_mul_poisson[where X="?X" and Y="?Y" and R="?A*?U" and F="?B*?V"]
  by (simp only: xy rx ry fx fy)
 have constant_diff: "biv_monom (x-y) 0 0=biv_monom x 0 0-biv_monom y 0 0"
   for x y::complex by (simp add: biv_monom_def monom_0)
 have constant_mult: "biv_monom (x*y) 0 0=biv_monom x 0 0*biv_monom y 0 0"
   for x y::complex by (simp add: biv_mult_monom)
 show ?thesis by (simp only: scaled constant_diff constant_mult; algebra)
qed

lemma crossing_poisson_implies_scalar:
 fixes p f::"complex poly" and a b s rho::nat
 assumes rho: "0<rho" and bracket: "biv_poisson
 (biv_monom 1 a b*biv_univariate_eval p (biv_monom 1 s rho))
 (biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho))=
 biv_monom 1 a b*biv_univariate_eval p (biv_monom 1 s rho)"
 shows "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv p-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*p)=0"
proof -
 let ?W = "biv_monom 1 s rho::complex bivariate"
 let ?A = "biv_monom 1 a b::complex bivariate"
 let ?B = "biv_monom 1 1 1::complex bivariate"
 let ?C = "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv p-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f)*p)"
 have eval_variable: "biv_univariate_eval [:0,1:] ?W=?W"
  by (simp add: biv_univariate_eval_pCons biv_monom_def monom_0 one_pCons;
      simp only: crossing_inner_unit smult_1_left)
 have evaluated: "biv_univariate_eval ?C ?W=
 (biv_monom (of_nat rho- of_nat s) 0 0)*?W*biv_univariate_eval f ?W*biv_univariate_eval(pderiv p) ?W-
 ((biv_monom (of_nat a- of_nat b) 0 0)*biv_univariate_eval f ?W+
 biv_monom (of_nat rho* of_nat a- of_nat s* of_nat b) 0 0*?W*biv_univariate_eval(pderiv f) ?W)*biv_univariate_eval p ?W"
  by (simp only: biv_univariate_eval_diff biv_univariate_eval_add biv_univariate_eval_mult
   biv_univariate_eval_const eval_variable)
 have scaled: "?A*?B*biv_univariate_eval ?C ?W=?A*?B*biv_univariate_eval p ?W"
  using crossing_poisson_formula[where s=s and rho=rho and p=p and f=f and a=a and b=b] bracket
  by (simp only: evaluated[symmetric] bracket; simp only: mult_ac)
 have equal: "biv_univariate_eval ?C ?W=biv_univariate_eval p ?W"
  using scaled by simp
 have scalar: "?C=p" by (rule crossing_substitution_injective[OF rho equal])
 show ?thesis using scalar by (simp add: algebra_simps)
qed

lemma crossing_scalar_to_GenComp:
 fixes rho s a b::nat and p f::"complex poly"
 assumes direction: "s<rho" and base: "b<a"
   and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv p-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*p)=0"
 shows "GenComp(rho-s)(a-b)(rho*a-s*b) p f"
proof -
 have first: "s*b\<le>rho*b" by (rule mult_le_mono1) (use direction in arith)
 have second: "rho*b\<le>rho*a" by (rule mult_le_mono2) (use base in arith)
 have product: "s*b\<le>rho*a" using first second by arith
 show ?thesis using scalar direction base product
  by (simp add: GenComp_def of_nat_diff)
qed

section \<open>Strict Crossing Exclusion\<close>

lemma strict_crossing_bracket_one_forces_constant_factors:
  fixes R F::"complex bivariate" and d ell::nat
  assumes d: "0<d" and direction: "d<ell" and coprime: "coprime ell d"
    and rhom: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight (int ell) (-int d) u=-int d"
    and fhom: "\<And>u. u\<in>biv_support F \<Longrightarrow> pair_weight (int ell) (-int d) u=int ell"
    and bracket: "biv_poisson R F=1"
  shows "\<exists>A B::complex poly. A\<noteq>0 \<and> B\<noteq>0 \<and>
    R=biv_monom 1 0 1*biv_univariate_eval A (biv_monom 1 d ell) \<and>
    F=biv_monom 1 1 0*biv_univariate_eval B (biv_monom 1 d ell) \<and> degree A=0 \<and> degree B=0"
proof -
  obtain c e A B where c: "c\<noteq>0" and e: "e\<noteq>0" and A: "coeff A 0=1" and B: "coeff B 0=1"
    and rshape: "R=biv_monom c 0 0*(biv_monom 1 0 1*biv_univariate_eval A (biv_monom 1 d ell))"
    and fshape: "F=biv_monom e 0 0*(biv_monom 1 1 0*biv_univariate_eval B (biv_monom 1 d ell))"
    using strict_crossing_opposite_generator_face_shapes[OF d direction coprime rhom fhom bracket]
      by blast
  let ?A = "[:c:]*A" let ?B = "[:e:]*B"
  have an: "?A\<noteq>0" and bn: "?B\<noteq>0" using c e A B by auto
  have rs: "R=biv_monom 1 0 1*biv_univariate_eval ?A (biv_monom 1 d ell)"
    by (simp add: rshape biv_univariate_eval_mult biv_univariate_eval_smult mult_ac)
  have fs: "F=biv_monom 1 1 0*biv_univariate_eval ?B (biv_monom 1 d ell)"
    by (simp add: fshape biv_univariate_eval_mult biv_univariate_eval_smult mult_ac)
  have br: "biv_poisson (biv_monom 1 0 1*biv_univariate_eval ?A (biv_monom 1 d ell))
    (biv_monom 1 1 0*biv_univariate_eval ?B (biv_monom 1 d ell))=1" using bracket by (simp only: rs fs)
  have ell: "0<ell" using d direction by arith
  have degrees: "degree ?A=0 \<and> degree ?B=0"
    by (rule poisson_opposite_crossing_bases_eq_one_forces_degree_zero[OF ell an bn br])
  show ?thesis by (intro exI[of _ ?A] exI[of _ ?B]) (use an bn rs fs degrees in auto)
qed

lemma strict_crossing_nonmonomial_face_excludes_bracket_one:
  fixes R F::"complex bivariate" and d ell::nat
  assumes d: "0<d" and direction: "d<ell" and coprime: "coprime ell d"
    and rhom: "\<And>u. u\<in>biv_support R \<Longrightarrow> pair_weight (int ell) (-int d) u=-int d"
    and fhom: "\<And>u. u\<in>biv_support F \<Longrightarrow> pair_weight (int ell) (-int d) u=int ell"
    and nonmonomial: "1<card (biv_support R)"
  shows "biv_poisson R F\<noteq>1"
proof
  assume bracket: "biv_poisson R F=1"
  obtain A B where an: "A\<noteq>0" and bn: "B\<noteq>0"
    and rs: "R=biv_monom 1 0 1*biv_univariate_eval A (biv_monom 1 d ell)"
    and fs: "F=biv_monom 1 1 0*biv_univariate_eval B (biv_monom 1 d ell)"
    and adegree: "degree A=0" and bdegree: "degree B=0"
    using strict_crossing_bracket_one_forces_constant_factors[OF d direction coprime rhom fhom bracket]
      by blast
  have aconstant: "A=[:coeff A 0:]"
  proof (rule poly_eqI)
    fix n show "coeff A n=coeff [:coeff A 0:] n"
      using adegree by (cases n) (simp_all add: coeff_eq_0)
  qed
  have ac: "coeff A 0\<noteq>0" using aconstant an by auto
  have eval_constant: "biv_univariate_eval A (biv_monom 1 d ell)=biv_monom (coeff A 0) 0 0"
    using arg_cong[OF aconstant, where f="\<lambda>p. biv_univariate_eval p (biv_monom 1 d ell)"]
    by (simp only: biv_univariate_eval_const)
  have single: "R=biv_monom (coeff A 0) 0 1"
  proof -
    have "R=biv_monom 1 0 1*biv_monom (coeff A 0) 0 0"
      using rs by (simp only: eval_constant)
    then show ?thesis by (simp only: biv_mult_monom; simp)
  qed
  have support: "biv_support R={(0,1)}"
    using ac by (auto simp: single biv_support_def)
  show False using nonmonomial by (simp add: support)
qed

end
