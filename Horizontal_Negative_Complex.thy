theory Horizontal_Negative_Complex
  imports Horizontal_Companion_Reduction Crossing_Base_Exclusions Crossing_Cut_Analysis
    Scalar_Companion_Classification Weyl_Symbol_Contractions Diagonal_Binomial_Dispatch
    Fourier_Weyl_Automorphism
begin

hide_const (open) Fourier_Weyl_Automorphism.Q

text \<open>Small scalar reconstruction and height, horizontal and negative crossing
exclusions, small-crossing cut multiplicity, and complex generation.\<close>

section \<open>Small Scalar Reconstruction\<close>

lemma smallDegreeCrossing_exact_scalar_reconstruction:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "\<exists>c::complex. \<exists>p f::complex poly.
 c\<noteq>0 \<and> coeff p 0=1 \<and>
 ggv_root H=biv_monom c 0 0*(biv_monom 1 (ggv_r H)(ggv_t H)*biv_univariate_eval p (biv_monom 1 (ggv_s H)(ggv_rho H))) \<and>
 ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H)) \<and>
 poly f 0\<noteq>0 \<and> degree f=1 \<and>
 GenComp(ggv_rho H-ggv_s H)(ggv_r H-ggv_t H)(ggv_rho H*ggv_r H-ggv_s H*ggv_t H) p f"
proof -
 let ?R = "ggv_root H" let ?F = "ggv_companion H"
 let ?rho = "ggv_rho H" let ?s = "ggv_s H"
 let ?r = "ggv_r H" let ?t = "ggv_t H"
 let ?W = "biv_monom 1 ?s ?rho::complex bivariate"
 have s: "0<?s" and rho: "0<?rho" and direction: "is_direction(int ?rho)(-int ?s)"
  and R: "?R\<noteq>0"
  and hom: "weighted_homogeneous(int ?rho)(-int ?s)(ggv_weight H) ?R"
  and start: "(?r,?t)\<in>biv_support ?R"
  and minimal: "\<forall>e\<in>biv_support ?R. ?r\<le>fst e"
  and crossing: "?t<?r" and bracket: "biv_poisson ?R ?F=?R"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have strict: "?s<?rho" using direction by (simp add: is_direction_def)
 have primitive: "coprime ?rho ?s" using direction
   by (simp add: is_direction_def coprime_iff_gcd_eq_1)
 have homogeneous: "\<And>e. e\<in>biv_support ?R \<Longrightarrow> pair_weight(int ?rho)(-int ?s)e=ggv_weight H"
  using hom unfolding weighted_homogeneous_def by blast
 obtain a b q where q0: "coeff q 0\<noteq>0" and base: "(a,b)\<in>biv_support ?R"
  and ray: "\<forall>e\<in>biv_support ?R. \<exists>k::nat. e=(a+?s*k,b+?rho*k)"
  and shape: "?R=biv_monom 1 a b*biv_univariate_eval q ?W"
  using crossing_base_shape_with_occupied_base[OF s strict primitive R homogeneous] by blast
 obtain k where start_eq: "(?r,?t)=(a+?s*k,b+?rho*k)" using ray start by blast
 have lower: "?r\<le>a" using bspec[OF minimal base] by (simp only: fst_conv)
 have a: "a=?r" using start_eq lower by (simp add: prod_eq_iff; arith)
 have zero: "?s*k=0" using start_eq a by (simp add: prod_eq_iff)
 have k: "k=0" using zero s by simp
 have b: "b=?t" using start_eq k by simp
 let ?c = "coeff q 0"
 let ?p = "smult (inverse ?c) q"
 have p0: "coeff ?p 0=1" using q0 by simp
 have evaluated: "biv_univariate_eval ?p ?W=biv_monom (inverse ?c) 0 0*biv_univariate_eval q ?W"
  by (rule biv_univariate_eval_smult)
 have scalar_unit: "biv_monom ?c 0 0*biv_monom (inverse ?c) 0 0=1"
  using q0 by (simp add: biv_mult_monom biv_monom_def monom_0 one_pCons)
 have Rshape: "?R=biv_monom ?c 0 0*(biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W)"
  using shape by (simp only: a b evaluated; simp add: mult_ac scalar_unit)
 obtain f where f0: "poly f 0\<noteq>0" and degree: "degree f=1"
  and Fshape: "?F=biv_monom 1 1 1*biv_univariate_eval f ?W"
  using small_crossing_companion_linear_shape[OF data] by blast
 have Rshape_const: "?R=[:[:?c:]:]*(biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W)"
  using Rshape by (simp only: biv_monom_def monom_0)
 have scaled: "[:[:?c:]:]*biv_poisson (biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W) ?F=
  [:[:?c:]:]*(biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W)"
  using bracket by (simp only: Rshape_const biv_poisson_const_left)
 have scalar_nonzero: "[:[:?c:]:]\<noteq>(0::complex bivariate)" using q0 by simp
 have unscaled: "biv_poisson (biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W) ?F=
   biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W"
   using scaled by (simp only: mult_left_cancel[OF scalar_nonzero])
 have normalized: "biv_poisson (biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W)
  (biv_monom 1 1 1*biv_univariate_eval f ?W)=biv_monom 1 ?r ?t*biv_univariate_eval ?p ?W"
  using unscaled by (simp only: Fshape)
 have scalar: "[:of_nat ?rho- of_nat ?s:]*[:0,1:]*f*pderiv ?p-
 (([:of_nat ?r- of_nat ?t:]*f+[:of_nat ?rho* of_nat ?r- of_nat ?s* of_nat ?t:]*[:0,1:]*pderiv f+1)*?p)=0"
  by (rule crossing_poisson_implies_scalar[OF rho normalized])
 have general: "GenComp(?rho-?s)(?r-?t)(?rho*?r-?s*?t) ?p f"
  by (rule crossing_scalar_to_GenComp[OF strict crossing scalar])
 show ?thesis by (rule exI[where x="?c"], rule exI[where x="?p"], rule exI[where x=f])
  (use q0 p0 Rshape Fshape f0 degree general in blast)
qed

section \<open>Horizontal Crossing Support\<close>

lemma horizontal_base_support_iff:
 "e\<in>biv_support(biv_monom 1 a 0 * biv_univariate_eval(g::complex poly)(biv_monom 1 0 1)) \<longleftrightarrow>
 fst e = a \<and> snd e\<in>sparse_support g"
 by (simp only: biv_support_def horizontal_base_coeff_general sparse_support_def;
     auto split: if_splits)

lemma horizontal_base_nonpos_of_support_ge:
 assumes support: "\<forall>j\<in>sparse_support(g::complex poly). a\<le>j"
 shows "\<forall>e\<in>biv_support(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)). pair_grade e\<le>0"
proof (intro ballI)
 fix e assume member: "e\<in>biv_support(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1))"
 have coordinates: "fst e = a" and index: "snd e\<in>sparse_support g"
   using iffD1[OF horizontal_base_support_iff member] by blast+
 have bound: "a\<le>snd e" by (rule bspec[OF support index])
 have cast_bound: "int a\<le>int(snd e)" using bound by (simp only: of_nat_le_iff)
 show "pair_grade e\<le>0" using cast_bound by (simp only: pair_grade_def coordinates; arith)
qed

lemma horizontal_base_nonneg_of_support_le:
 assumes support: "\<forall>j\<in>sparse_support(g::complex poly). j\<le>a"
 shows "\<forall>e\<in>biv_support(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)). 0\<le>pair_grade e"
proof (intro ballI)
 fix e assume member: "e\<in>biv_support(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1))"
 have coordinates: "fst e = a" and index: "snd e\<in>sparse_support g"
   using iffD1[OF horizontal_base_support_iff member] by blast+
 have bound: "snd e\<le>a" by (rule bspec[OF support index])
 have cast_bound: "int(snd e)\<le>int a" using bound by (simp only: of_nat_le_iff)
 show "0\<le>pair_grade e" using cast_bound by (simp only: pair_grade_def coordinates; arith)
qed

lemma support_grade_nonneg_pow:
 fixes R::"complex bivariate"
 assumes nonnegative: "\<forall>e\<in>biv_support R. 0\<le>pair_grade e"
 shows "\<forall>e\<in>biv_support(R ^ k). 0\<le>pair_grade e"
proof -
 have bound: "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight ( - 1) 1 e\<le>0"
  using nonnegative by (simp add: pair_weight_def pair_grade_def)
 have power: "\<And>e. e\<in>biv_support(R ^ k) \<Longrightarrow> pair_weight ( - 1) 1 e\<le>int k * 0"
  by (rule corner_support_weight_power[OF bound])
 show ?thesis using power by (simp add: pair_weight_def pair_grade_def)
qed

lemma horizontal_crossing_support_straddles:
 fixes P::"complex poly_operator" and mu::complex and g::"complex poly"
 assumes mu: "mu\<noteq>0"
 and face:
   "leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)) ^ k"
 and crossing: "strict_crossing 1 0 P"
 shows "(\<exists>j\<in>sparse_support g. j < a) \<and> (\<exists>j\<in>sparse_support g. a < j)"
proof (intro conjI)
 let ?R="biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
 have transport: "biv_support(leading_form 1 0 P) = biv_support(?R ^ k)"
  using mu by (auto simp: face biv_support_def biv_coeff_def)
 show "\<exists>j\<in>sparse_support g. j < a"
 proof (rule ccontr)
  assume "\<not>(\<exists>j\<in>sparse_support g. j < a)"
  then have ge: "\<forall>j\<in>sparse_support g. a\<le>j" by auto
  have base: "\<forall>e\<in>biv_support ?R. pair_grade e\<le>0"
    by (rule horizontal_base_nonpos_of_support_ge[OF ge])
  have power: "\<forall>e\<in>biv_support(?R ^ k). pair_grade e\<le>0" by (rule support_grade_nonpos_pow[OF base])
  show False using crossing power by (auto simp: strict_crossing_def transport)
 qed
 show "\<exists>j\<in>sparse_support g. a < j"
 proof (rule ccontr)
  assume "\<not>(\<exists>j\<in>sparse_support g. a < j)"
  then have le: "\<forall>j\<in>sparse_support g. j\<le>a" by auto
  have base: "\<forall>e\<in>biv_support ?R. 0\<le>pair_grade e"
    by (rule horizontal_base_nonneg_of_support_le[OF le])
  have power: "\<forall>e\<in>biv_support(?R ^ k). 0\<le>pair_grade e" by (rule support_grade_nonneg_pow[OF base])
  show False using crossing power by (auto simp: strict_crossing_def transport)
 qed
qed

lemma horizontal_zero_order_le_coeff_index:
 fixes g::"complex poly"
 assumes coefficient: "coeff g j\<noteq>0"
 shows "rootMultiplicity 0 g\<le>j"
proof -
 have g: "g\<noteq>0" using coefficient by auto
 have divides: "[:0,1:] ^ order 0 g dvd g" using order_1[of 0 g] by simp
 obtain q where shape: "g = [:0,1:] ^ order 0 g * q" using divides by (elim dvdE)
 have X: "[:0,1:] ^ order 0 g = monom (1::complex)(order 0 g)" by (simp add: monom_altdef)
 have coefficient_formula: "coeff g j = (if j < order 0 g then 0 else coeff q (j - order 0 g))"
 proof -
   have "coeff g j = coeff ([:0,1:] ^ order 0 g * q) j"
     by (rule arg_cong[where f="\<lambda>p. coeff p j", OF shape])
   also have "... = coeff (monom (1::complex)(order 0 g) * q) j"
     by (simp only: X)
   also have "... = (if j < order 0 g then 0 else coeff q (j - order 0 g))"
     by (simp only: coeff_monom_mult mult_1_left)
   finally show ?thesis .
 qed
 have index: "order 0 g\<le>j"
 proof (rule ccontr)
   assume "\<not>order 0 g\<le>j" then have below: "j < order 0 g" by arith
   have zero: "coeff g j = 0" by (simp only: coefficient_formula below if_True)
   show False using coefficient zero by contradiction
 qed
 show ?thesis by (simp only: rootMultiplicity_eq_order[OF g]; rule index)
qed

lemma horizontal_crossing_order_bounds:
 fixes P::"complex poly_operator" and mu::complex and g::"complex poly"
 assumes mu: "mu\<noteq>0"
 and face:
   "leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)) ^ k"
 and crossing: "strict_crossing 1 0 P"
 shows "rootMultiplicity 0 g < a \<and> a < degree g"
proof -
 obtain j t where j: "j\<in>sparse_support g" and ja: "j < a" and t: "t\<in>sparse_support g" and at: "a < t"
  using horizontal_crossing_support_straddles[OF mu face crossing] by blast
 have order: "rootMultiplicity 0 g\<le>j" by (rule horizontal_zero_order_le_coeff_index) (use j in simp)
 have degree: "t\<le>degree g" by (rule le_degree) (use t in simp)
 show ?thesis using order degree ja at by arith
qed

lemma horizontal_face_termCount_le_mass:
 fixes P::"complex poly_operator" and mu::complex and g::"complex poly"
 assumes P: "P\<in>weyl_algebra" and mu: "mu\<noteq>0"
 and face:
   "leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)) ^ k"
 shows "termCount(g ^ k)\<le>weyl_mass P"
 by (rule crossingFace_general_termCount_le_mass[where rho=1 and s=0 and b=0, OF P mu])
    (simp, simp add: face)

section \<open>Negative Crossing\<close>

lemma negativeCrossingExclusion_of_GGV:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
 and mass: "weyl_mass P\<le>6" and s: "1\<le>s" and direction: "s<rho" and primitive: "coprime rho s"
 shows "\<not>strict_crossing(int rho)(-int s)P"
proof
 assume crossing: "strict_crossing(int rho)(-int s)P"
 have spos: "0<s" using s by arith
 have dir: "is_direction(int rho)(-int s)"
  using primitive direction unfolding is_direction_def coprime_iff_gcd_eq_1 by simp
 obtain mu k a b r f where mu: "mu\<noteq>0" and k: "2\<le>k" and base: "b<a" and r0: "coeff r 0=1" and r: "0<degree r"
 and face:
   "leading_form(int rho)(-int s)P=[:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r(biv_monom 1 s rho))^k"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
  using strictCounterexample_crossing_scalar_of_GGV[OF inputs pair spos direction primitive dir crossing]
    by blast
 have P: "P\<in>weyl_algebra" using pair unfolding is_counterexample_pair_def by blast
 have terms: "termCount(r^k)\<le>6"
  using crossingFace_general_termCount_le_mass[OF P mu direction face] mass by arith
 have parameters: "k=2 \<and> a=1 \<and> b=0"
  using crossing_mass_six_parameters_of_scalar[OF spos direction base k r0 r scalar terms] by blast
 have comp: "Comp rho s r f" using scalar parameters unfolding Comp_def by simp
 have zero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have square_terms: "termCount(r^2)\<le>6" using terms parameters by simp
 obtain lam where lam: "lam\<noteq>0" and rform: "r=(1-[:lam:]*[:0,1:])^2" and rho: "rho=2*s+1"
  using Comp_classification[OF comp s direction r zero square_terms] by blast
 have parameter: "(2-1)*rho=2*s+1" using rho by simp
 have face': "leading_form(int rho)(-int s)P=[:[:mu:]:]*(biv_monom 1 1 0)^2*
 (1+[:[:-lam:]:]*(biv_monom 1 1 0)^s*(biv_monom 1 0 1)^rho)^(2*2)"
 proof -
  let ?W="biv_monom (1::complex) s rho"
  have input: "1-[:lam:]*[:0,1:]=[:1,-lam:]"
   by (simp add: one_pCons diff_pCons)
  have scalar_constant: "biv_monom c 0 0=[:[:c:]:]" for c::complex
   by (simp add: biv_monom_def monom_0)
  have linear: "biv_univariate_eval (1-[:lam:]*[:0,1:]) ?W=1+[:[:-lam:]:]*?W"
  proof -
   have evaluated: "biv_univariate_eval [:1,-lam:] ?W=1+?W*[:[:-lam:]:]"
    by (simp only: biv_univariate_eval_pCons biv_univariate_eval_zero scalar_constant
      mult_zero_right add_0_right one_pCons[symmetric])
   have transported: "biv_univariate_eval (1-[:lam:]*[:0,1:]) ?W=1+?W*[:[:-lam:]:]"
    by (subst input) (rule evaluated)
   show ?thesis by (rule trans[OF transported]) (simp only: mult.commute)
  qed
  have evaluation: "biv_univariate_eval r ?W=(1+[:[:-lam:]:]*?W)^2"
   by (simp only: rform coefficient_hom_power[OF biv_univariate_eval_hom] linear)
  have Wfactor: "?W=(biv_monom 1 1 0)^s*(biv_monom 1 0 1)^rho"
   by (subst biv_monom_factor) (simp add: biv_monom_def monom_0 pCons_one smult_1_left)
  have k2: "k=2" and a1: "a=1" and b0: "b=0" using parameters by blast+
  have normalized:
    "leading_form(int rho)(-int s)P=[:[:mu:]:]*(biv_monom 1 1 0*((1+[:[:-lam:]:]*?W)^2))^2"
   using face by (simp only: k2 a1 b0 evaluation)
  show ?thesis
   by (rule trans[OF normalized]; simp only: Wfactor power_mult_distrib power_mult[symmetric];
     simp add: mult.assoc)
 qed
 have forbidden: "leading_form(int rho)(-int s)P\<noteq>[:[:mu:]:]*(biv_monom 1 1 0)^2*
 (1+[:[:-lam:]:]*(biv_monom 1 1 0)^s*(biv_monom 1 0 1)^rho)^(2*2)"
 proof -
  have X: "(biv_monom 1 1 0::complex bivariate)=[:[:0,1:]:]"
   by (simp add: biv_monom_def monom_altdef)
  have Y: "(biv_monom 1 0 1::complex bivariate)=[:0,1:]"
   by (simp add: biv_monom_def monom_altdef pCons_one)
  have two: "2\<le>(2::nat)" and prime: "prime(2::nat)" by simp_all
  have alpha: "-lam\<noteq>0" using lam by simp
  show ?thesis using purePowerFaceExclusion_of_GGV[OF inputs two parameter prime alpha mu pair]
   by (simp only: X Y not_False_eq_True)
 qed
 show False using forbidden face' by blast
qed

section \<open>Small Scalar Height\<close>

lemma smallDegreeCrossing_root_degreeOf_Y:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "degree(ggv_root H)=ggv_v H"
proof -
 have s: "0<ggv_s H"
  and hom: "weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(ggv_weight H)(ggv_root H)"
  and endpt: "(ggv_u H,ggv_v H)\<in>biv_support(ggv_root H)"
  and bound: "\<forall>e\<in>biv_support(ggv_root H). fst e\<le>ggv_u H"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have ybound: "snd e\<le>ggv_v H" if e: "e\<in>biv_support(ggv_root H)" for e
 proof -
  have ew: "pair_weight(int(ggv_rho H))(-int(ggv_s H))e=ggv_weight H"
   by (rule bspec[OF hom[unfolded weighted_homogeneous_def] e])
  have cw: "pair_weight(int(ggv_rho H))(-int(ggv_s H))(ggv_u H,ggv_v H)=ggv_weight H"
   by (rule bspec[OF hom[unfolded weighted_homogeneous_def] endpt])
  have raw_e: "int(fst e)*int(ggv_rho H)-int(snd e)*int(ggv_s H)=ggv_weight H"
   using ew by (simp add: pair_weight_def)
  have raw_c: "int(ggv_u H)*int(ggv_rho H)-int(ggv_v H)*int(ggv_s H)=ggv_weight H"
   using cw by (simp add: pair_weight_def)
  have weight: "int(ggv_s H)*(int(snd e)-int(ggv_v H))=
   int(ggv_rho H)*(int(fst e)-int(ggv_u H))"
   using raw_e raw_c by (simp only: algebra_simps; linarith)
  have xbound: "fst e\<le>ggv_u H" by (rule bspec[OF bound e])
  have nonpositive: "int(ggv_rho H)*(int(fst e)-int(ggv_u H))\<le>0"
   by (rule mult_nonneg_nonpos) (use xbound in auto)
  show ?thesis
  proof (rule ccontr)
   assume "\<not>snd e\<le>ggv_v H"
   then have positive: "0<int(snd e)-int(ggv_v H)" by simp
   have product: "0<int(ggv_s H)*(int(snd e)-int(ggv_v H))"
    by (rule mult_pos_pos) (use s positive in auto)
   show False using weight product nonpositive by arith
  qed
 qed
 show ?thesis by (rule biv_degree_eq_of_occupied_max_y[OF endpt ybound])
qed

lemma smallDegreeCrossing_scalar_degree_eq_height:
 fixes P Q::"complex poly_operator"
 fixes c::complex and p::"complex poly"
 assumes data: "ggv_small_degree_crossing_data P Q H" and c: "c\<noteq>0" and p0: "coeff p 0=1"
   and shape:
     "ggv_root H=biv_monom c 0 0*(biv_monom 1 (ggv_r H)(ggv_t H)*biv_univariate_eval p (biv_monom 1 (ggv_s H)(ggv_rho H)))"
 shows "degree p=ggv_h H"
proof -
 have rho: "0<ggv_rho H"
  and hom: "weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(ggv_weight H)(ggv_root H)"
  and height: "ggv_v H=ggv_t H+ggv_rho H*ggv_h H"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have rp: "0<int(ggv_rho H)" using rho by simp
 have special_degree: "degree(map_poly (\<lambda>q. poly q 1)(ggv_root H))=ggv_v H"
  using homogeneous_specialization_natDegree_eq_degreeOf_Y[where F="ggv_root H", OF rp hom]
   smallDegreeCrossing_root_degreeOf_Y[OF data] by simp
 have mult: "map_poly (\<lambda>q. poly q 1) (F*G)=map_poly (\<lambda>q. poly q 1) F*map_poly (\<lambda>q. poly q 1) G"
   for F G::"complex bivariate"
  using cut_specialize_hom unfolding coefficient_hom_def by blast
 have special_shape: "map_poly (\<lambda>q. poly q 1)(ggv_root H)=
  [:c:]*([:0,1:]^(ggv_t H)*pcompose p ([:0,1:]^(ggv_rho H)))"
  by (simp only: shape crossing_cut_specialize_mult crossing_cut_specialize_monom
    crossing_substitution_eval power_0 mult_1_right one_pCons[symmetric] mult_1_left)
 have composition: "pcompose p ([:0,1:]^(ggv_rho H))\<noteq>0"
 proof (rule ccontr)
  assume "\<not>pcompose p ([:0,1:]^(ggv_rho H))\<noteq>0"
  then have evaluate: "poly(pcompose p ([:0,1:]^(ggv_rho H)))0=0" by simp
  have nz: "ggv_rho H\<noteq>0" using rho by arith
  have zero_power: "(0::complex)^(ggv_rho H)=0" using nz by simp
  have at_zero: "poly p 0=0"
   using evaluate by (simp only: poly_pcompose poly_power poly_pCons poly_0
     mult_zero_right mult_zero_left add_0_right add_0_left zero_power)
  have normalized: "poly p 0=1" using p0 by (simp only: poly_0_coeff_0)
  show False using at_zero normalized by simp
 qed
 have variable_nonzero: "([:0,1:]::complex poly)\<noteq>0" by simp
 have variable_degree: "degree([:0,1:]::complex poly)=1" by simp
 have power_degree: "degree(([:0,1:]::complex poly)^n)=n" for n
   by (simp only: degree_power_eq[OF variable_nonzero] variable_degree mult_1_right)
 have degree_equation: "ggv_t H+degree p*ggv_rho H=ggv_v H"
  using special_degree
    by (simp only: special_shape; simp add: degree_mult_eq c composition degree_pcompose
        power_degree)
 have product: "degree p*ggv_rho H=ggv_h H*ggv_rho H"
  using degree_equation height by (simp add: mult.commute)
 show ?thesis using product rho by simp
qed

lemma smallDegreeCrossing_scalar_root_at_height:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "\<exists>c::complex. \<exists>p f::complex poly. \<exists>alpha::complex.
 c\<noteq>0 \<and> coeff p 0=1 \<and>
 ggv_root H=biv_monom c 0 0*(biv_monom 1 (ggv_r H)(ggv_t H)*biv_univariate_eval p (biv_monom 1 (ggv_s H)(ggv_rho H))) \<and>
 ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H)) \<and>
 degree p=ggv_h H \<and> alpha\<noteq>0 \<and> poly p alpha=0 \<and> rootMultiplicity alpha p=ggv_h H"
proof -
 obtain c p f where c: "c\<noteq>0" and p0: "coeff p 0=1"
  and Rshape:
    "ggv_root H=biv_monom c 0 0*(biv_monom 1 (ggv_r H)(ggv_t H)*biv_univariate_eval p (biv_monom 1 (ggv_s H)(ggv_rho H)))"
  and Fshape:
    "ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H))"
  and degree: "degree f=1"
  and general: "GenComp(ggv_rho H-ggv_s H)(ggv_r H-ggv_t H)(ggv_rho H*ggv_r H-ggv_s H*ggv_t H) p f"
  using smallDegreeCrossing_exact_scalar_reconstruction[OF data] by blast
 have height: "degree p=ggv_h H"
   by (rule smallDegreeCrossing_scalar_degree_eq_height[OF data c p0 Rshape])
 have direction: "is_direction(int(ggv_rho H))(-int(ggv_s H))" and h: "2\<le>ggv_h H"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have delta: "0<ggv_rho H-ggv_s H" using direction by (simp add: is_direction_def)
 have normalized: "poly p 0=1" using p0 by (simp add: poly_0_coeff_0)
 have positive: "0<degree p" using height h by arith
 obtain alpha where alpha: "alpha\<noteq>0" and root: "poly p alpha=0" and multiplicity: "rootMultiplicity alpha p=degree p"
  using GenComp_exists_full_multiplicity_root[OF general delta normalized positive degree] by blast
 have multiplicity_height: "rootMultiplicity alpha p=ggv_h H"
  using multiplicity height by simp
 have witness: "c\<noteq>0 \<and> coeff p 0=1 \<and>
  ggv_root H=biv_monom c 0 0*(biv_monom 1 (ggv_r H)(ggv_t H)*biv_univariate_eval p (biv_monom 1 (ggv_s H)(ggv_rho H))) \<and>
  ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H)) \<and>
  degree p=ggv_h H \<and> alpha\<noteq>0 \<and> poly p alpha=0 \<and> rootMultiplicity alpha p=ggv_h H"
  by (intro conjI; fact c p0 Rshape Fshape height alpha root multiplicity_height)
 show ?thesis
  by (rule exI[where x=c]; rule exI[where x=p]; rule exI[where x=f]; rule exI[where x=alpha]; fact
      witness)
qed

section \<open>Horizontal Mass Six Shape\<close>

lemma horizontal_counterexample_mass_six_scalar_shape:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
 and crossing: "strict_crossing 1 0 P" and mass: "weyl_mass P\<le>6"
 shows "\<exists>mu c beta::complex. mu\<noteq>0 \<and> c\<noteq>0 \<and> beta\<noteq>0 \<and>
 leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 1 0 * biv_univariate_eval ([:c:] * [: - beta,1:] ^ 2)(biv_monom 1 0 1)) ^ 2"
proof -
 obtain mu k a g f where mu: "mu\<noteq>0" and k: "2\<le>k" and g: "g\<noteq>0"
 and face:
   "leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)) ^ k"
 and scalar: "f * pderiv g - [:of_nat a:] * pderiv f * g = g"
 using horizontal_counterexample_scalar_of_GGV[OF inputs pair] by blast
 have comp: "HorizComp a g f" using scalar unfolding HorizComp_def by blast
 have bounds: "rootMultiplicity 0 g < a \<and> a < degree g"
   by (rule horizontal_crossing_order_bounds[OF mu face crossing])
 have P: "P\<in>weyl_algebra" using pair unfolding is_counterexample_pair_def by blast
 have terms: "termCount(g ^ k)\<le>6"
  using horizontal_face_termCount_le_mass[OF P mu face] mass by arith
 have positive: "0 < degree g" using bounds by arith
 have parameters: "k = 2 \<and> a = 1"
   using HorizComp_mass_six_parameters[OF comp positive _ _ k terms] bounds by blast
 have special: "HorizComp 1 g f" using comp parameters by simp
 have zero: "rootMultiplicity 0 g < 1" using bounds parameters by simp
 have square_terms: "termCount(g ^ 2)\<le>6" using terms parameters by simp
 obtain c beta where c: "c\<noteq>0" and beta: "beta\<noteq>0" and shape: "g = [:c:] * [: - beta,1:] ^ 2"
  using HorizComp_mass_six_quadratic[OF special positive zero square_terms] by blast
 show ?thesis using mu c beta face parameters shape by blast
qed

lemma horizontal_quadratic_normalize:
 fixes c beta::complex
 assumes beta: "beta\<noteq>0"
 shows "[:c:] * [: - beta,1:] ^ 2 = [:c * beta ^ 2:] * (1 + [: - inverse beta:] * [:0,1:]) ^ 2"
proof -
 have linear: "[: - beta,1:] = [: - beta:] * (1 + [: - inverse beta:] * [:0,1:])"
 proof (rule poly_eqI)
  fix n
  show "coeff [: - beta,1:] n = coeff ([: - beta:] * (1 + [: - inverse beta:] * [:0,1:])) n"
   using beta by (cases n; simp add: coeff_pCons' coeff_mult split: if_splits)
 qed
 have scalar_power: "([:z:]::complex poly) ^ m = [:z ^ m:]" for z::complex and m::nat
   by (induction m) (simp_all add: one_pCons)
 show ?thesis by (simp only: linear power_mult_distrib scalar_power; simp add: mult_ac)
qed

lemma horizontal_face_normalize:
 fixes mu c beta::complex
 assumes beta: "beta\<noteq>0"
 shows "[:[:mu:]:] * (biv_monom 1 1 0 * biv_univariate_eval ([:c:] * [: - beta,1:] ^ 2)(biv_monom 1 0 1)) ^ 2 = 
 [:[:mu * (c * beta ^ 2) ^ 2:]:] * (biv_monom 1 1 0) ^ 2 * 
 (1 + [:[: - inverse beta:]:] * biv_monom 1 0 1) ^ 4"
proof -
 have power: "biv_univariate_eval(g ^ k)W = (biv_univariate_eval g W) ^ k"
   for g::"complex poly" and W and k
  by (rule coefficient_hom_power[OF biv_univariate_eval_hom])
 have scalar_monom: "(biv_monom z 0 0::complex bivariate) = [:[:z:]:]" for z
   by (simp only: biv_monom_def monom_0)
 have eval_one: "biv_univariate_eval (1::complex poly) W = 1" for W::"complex bivariate"
   using biv_univariate_eval_hom[of W] by (simp add: coefficient_hom_def)
 have eval_X: "biv_univariate_eval ([:0,1:]::complex poly) W = W" for W::"complex bivariate"
   by (simp add: biv_univariate_eval_pCons scalar_monom pCons_one eval_one)
 let ?Y = "biv_monom 1 0 1::complex bivariate"
 let ?B = "1 + [:[: - inverse beta:]:] * ?Y"
 have eval_base: "biv_univariate_eval (1 + [: - inverse beta:] * [:0,1:]) ?Y = ?B"
   by (simp only: biv_univariate_eval_add biv_univariate_eval_mult biv_univariate_eval_const
     scalar_monom eval_one eval_X)
 have eval_quad:
   "biv_univariate_eval ([:c:] * [: - beta,1:] ^ 2) ?Y = [:[:c * beta ^ 2:]:] * ?B ^ 2"
   by (simp only: horizontal_quadratic_normalize[OF beta] biv_univariate_eval_mult
     biv_univariate_eval_const scalar_monom power eval_base)
 have constant_power: "([:[:z:]:]::complex bivariate) ^ k = [:[:z ^ k:]:]" for z::complex and k::nat
   by (induction k) (simp_all add: one_pCons)
 show ?thesis
   by (simp only: eval_quad power_mult_distrib constant_power power_mult[symmetric];
       simp add: mult_ac)
qed

section \<open>Small Crossing Cut Multiplicity\<close>

lemma smallDegreeCrossing_cutPoly_maxRootMult:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "max_root_mult(cut_poly(int(ggv_rho H))(-int(ggv_s H))(ggv_left H))=ggv_d H * ggv_h H"
proof -
 let ?rho="ggv_rho H" let ?s="ggv_s H" let ?d="ggv_d H"
 let ?r="ggv_r H" let ?t="ggv_t H" let ?h="ggv_h H"
 let ?W="biv_monom 1 ?s ?rho::complex bivariate"
 obtain c p f alpha where c: "c\<noteq>0" and p0: "coeff p 0=1"
 and shape: "ggv_root H=biv_monom c 0 0 * (biv_monom 1 ?r ?t * biv_univariate_eval p ?W)"
 and degree: "degree p= ?h" and alpha: "alpha\<noteq>0" and multiplicity: "rootMultiplicity alpha p= ?h"
 using smallDegreeCrossing_scalar_root_at_height[OF data] by blast
 have nu: "ggv_nu H\<noteq>0" and rho: "0< ?rho" and d: "1< ?d" and h: "2\<le> ?h" and t: "?t\<le> ?h"
 and face: "leading_form(int ?rho)(-int ?s)(ggv_left H)=[:[:ggv_nu H:]:] * (ggv_root H) ^ ?d"
 using data unfolding ggv_small_degree_crossing_data_def by blast+
 have scalar: "ggv_nu H * c ^ ?d\<noteq>0" using nu c by simp
 have scalar_monom: "biv_monom c 0 0=[:[:c:]:]"
   by (simp only: biv_monom_def monom_0)
 have scalar_product:
   "([:[:ggv_nu H:]:]::complex bivariate) * [:[:c ^ ?d:]:]=[:[:ggv_nu H * c ^ ?d:]:]"
   by simp
 have actualface:
   "leading_form(int ?rho)(-int ?s)(ggv_left H)=[:[:ggv_nu H * c ^ ?d:]:] * (biv_monom 1 ?r ?t * biv_univariate_eval p ?W) ^ ?d"
   by (simp only: face shape scalar_monom power_mult_distrib poly_const_pow mult.assoc[symmetric]
       scalar_product)
 have positive_d: "0< ?d" using d by arith
 have positive_degree: "0<degree p" using degree h by arith
 have bound: "?t\<le>degree p" using t degree by simp
 have full: "rootMultiplicity alpha p=degree p" using multiplicity degree by simp
 have maximum: "max_root_mult(cut_poly(int ?rho)(-int ?s)(ggv_left H))= ?d * degree p"
  by (rule crossingFace_general_cutPoly_maxRootMult_of_full_scalar_root[where T="ggv_left H" and mu="ggv_nu H * c ^ ?d" and p=p and rho="?rho" and s="?s" and a="?r" and b="?t" and k="?d" and alpha=alpha, OF scalar rho positive_d p0 alpha full positive_degree bound actualface])
 show ?thesis using maximum degree by simp
qed

section \<open>Horizontal Crossing\<close>

lemma horizontalCrossingExclusion_of_GGV:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q" and mass: "weyl_mass P\<le>6"
 shows "\<not>strict_crossing 1 0 P"
proof
 assume crossing: "strict_crossing 1 0 P"
 obtain mu c beta where mu: "mu\<noteq>0" and c: "c\<noteq>0" and beta: "beta\<noteq>0"
 and face:
   "leading_form 1 0 P=[:[:mu:]:]*(biv_monom 1 1 0*biv_univariate_eval ([:c:]*[:-beta,1:]^2)(biv_monom 1 0 1))^2"
  using horizontal_counterexample_mass_six_scalar_shape[OF inputs pair crossing mass] by blast
 have alpha: "-inverse beta\<noteq>0" using beta by simp
 have nu: "mu*(c*beta^2)^2\<noteq>0" using mu c beta by simp
 have face': "leading_form 1 0 P=[:[:mu*(c*beta^2)^2:]:]*(biv_monom 1 1 0)^2*
 (1+[:[:-inverse beta:]:]*biv_monom 1 0 1)^4"
  by (simp only: face horizontal_face_normalize[OF beta])
 have forbidden: "leading_form 1 0 P\<noteq>[:[:mu*(c*beta^2)^2:]:]*(biv_monom 1 1 0)^2*
 (1+[:[:-inverse beta:]:]*biv_monom 1 0 1)^4"
 proof -
  have X: "(biv_monom 1 1 0::complex bivariate)=[:[:0,1:]:]"
   by (simp add: biv_monom_def monom_altdef)
  have Y: "(biv_monom 1 0 1::complex bivariate)=[:0,1:]"
   by (simp add: biv_monom_def monom_altdef one_pCons)
  have two: "2\<le>(2::nat)" and parameter: "(2-1)*(1::nat)=2*0+1" and prime: "prime(2::nat)"
    by simp_all
  show ?thesis using purePowerFaceExclusion_of_GGV[OF inputs two parameter prime alpha nu pair]
   by (simp only: X Y; simp)
 qed
 show False using forbidden face' by blast
qed

section \<open>Complex Generation\<close>

lemma caseAlternative_contradiction:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
 and mass: "weyl_mass P\<le>6" and alternative: "case_alternative P"
 shows False
proof -
 have cases: "(\<exists>rho sigma::int. 0<rho \<and> -rho<sigma \<and> sigma\<le>0 \<and>
 gcd(nat(abs rho))(nat(abs sigma))=1 \<and> strict_crossing rho sigma P) \<or>
 10\<le>weyl_mass P \<or> two_root_total_symbol P"
  using alternative unfolding case_alternative_def by blast
 then show False
 proof (elim disjE)
  assume "\<exists>rho sigma::int. 0<rho \<and> -rho<sigma \<and> sigma\<le>0 \<and>
   gcd(nat(abs rho))(nat(abs sigma))=1 \<and> strict_crossing rho sigma P"
  then obtain rho sigma::int where rho: "0<rho" and lower: "-rho<sigma" and upper: "sigma\<le>0"
   and primitive: "gcd(nat(abs rho))(nat(abs sigma))=1" and crossing: "strict_crossing rho sigma P"
     by (elim exE conjE) assumption
  show False
  proof (cases "sigma=0")
   case True
   have rho1: "rho=1" using primitive rho True by simp
   have "strict_crossing 1 0 P" using crossing True rho1 by simp
   then show False using horizontalCrossingExclusion_of_GGV[OF inputs pair mass] by blast
  next
   case False
   define r::nat where "r=nat rho"
   define s::nat where "s=nat(-sigma)"
   have r: "int r=rho" using rho by (simp add: r_def)
   have s: "int s=-sigma" using upper by (simp add: s_def)
   have spos: "1\<le>s" using s upper False by arith
   have direction: "s<r" using r s lower by arith
   have abs_rho: "abs rho=rho" using rho by simp
   have abs_sigma: "abs sigma=-sigma" using upper by simp
   have gcd_rs: "gcd r s=1"
    using primitive by (simp only: abs_rho abs_sigma r_def s_def)
   have coprime: "coprime r s" by (simp only: coprime_iff_gcd_eq_1 gcd_rs)
   have crossing': "strict_crossing(int r)(-int s)P" using crossing r s by simp
   show False
     using negativeCrossingExclusion_of_GGV[OF inputs pair mass spos direction coprime] crossing'
       by blast
  qed
 next
  assume "10\<le>weyl_mass P"
  then show False using mass by arith
 next
  assume two: "two_root_total_symbol P"
  show False by (rule twoRoot_massSix_contradiction_of_GGV[OF inputs pair mass two])
 qed
qed

lemma massSixGeneration_complex_of_GGV:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and comm: "op_comp Q P-op_comp P Q=id" and mass: "weyl_mass P\<le>6"
 shows "op_adjoin {P,Q}=weyl_algebra"
proof (rule ccontr)
 assume non: "op_adjoin {P,Q}\<noteq>weyl_algebra"
 have pair: "is_counterexample_pair P Q" using P Q comm non
   unfolding is_counterexample_pair_def by blast
 have cases: "case_alternative P \<or> case_alternative(fourier_alg_hom P)"
  using inputs pair unfolding GGVInputs_def GGVCaseSplitInput_def by blast
 then show False
 proof
  assume "case_alternative P"
  then show False by (rule caseAlternative_contradiction[OF inputs pair mass])
 next
  assume alternative: "case_alternative(fourier_alg_hom P)"
  have pairF: "is_counterexample_pair(fourier_alg_hom P)(fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
  have massF: "weyl_mass(fourier_alg_hom P)\<le>6" using mass mass_fourierAlgHom[OF P] by simp
  show False by (rule caseAlternative_contradiction[OF inputs pairF massF alternative])
 qed
qed

end
