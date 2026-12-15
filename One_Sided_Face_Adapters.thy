theory One_Sided_Face_Adapters
  imports "HOL-Computational_Algebra.Polynomial" "HOL.Rat" Bivariate_Weighted_Symbols
begin

text \<open>One-sided grade ratios, symbol face adapters, diagonal vertex exposure, generator
extraction, and integer face dispatch.\<close>

section \<open>One Sided Ratios\<close>

definition one_sided_ratio :: "nat\<times>nat \<Rightarrow> rat" where
 "one_sided_ratio p=of_nat(fst p)/(of_nat(snd p)-1)"
lemma one_sided_denominator_positive:
 assumes grade: "fst p<snd p" and ne: "p\<noteq>(0,1)"
 shows "1<snd p" and "0<(of_nat(snd p)::rat)-1"
proof -
 have j: "1<snd p"
 proof (rule ccontr)
  assume "\<not>1<snd p"
  then have "fst p=0" "snd p=1" using grade by arith+
  then have "p=(0,1)" by (simp add: prod_eq_iff)
  with ne show False by contradiction
 qed
 show "1<snd p" by fact
 have "(1::rat)<of_nat(snd p)" using j by simp
 then show "0<(of_nat(snd p)::rat)-1" by simp
qed
lemma one_sided_ratio_bounds:
 assumes grade: "fst p<snd p" and ne: "p\<noteq>(0,1)"
 shows "0\<le>one_sided_ratio p \<and> one_sided_ratio p\<le>1"
proof -
 have den: "0<(of_nat(snd p)::rat)-1" by (rule one_sided_denominator_positive(2)[OF grade ne])
 have le: "fst p+1\<le>snd p" using grade by arith
 have cast: "(of_nat(fst p+1)::rat)\<le>of_nat(snd p)" using le by simp
 have "(of_nat(fst p)::rat)+1\<le>of_nat(snd p)" using cast by simp
 then have num: "(of_nat(fst p)::rat)\<le>of_nat(snd p)-1" by linarith
 show ?thesis unfolding one_sided_ratio_def using den num
   by (simp add: divide_nonneg_pos divide_le_eq)
qed
lemma one_sided_ratio_eq_one_iff:
 assumes grade: "fst p<snd p" and ne: "p\<noteq>(0,1)"
 shows "one_sided_ratio p=1 \<longleftrightarrow> snd p=fst p+1"
proof -
 have den: "0<(of_nat(snd p)::rat)-1" by (rule one_sided_denominator_positive(2)[OF grade ne])
 have casts: "((of_nat(fst p)::rat)=of_nat(snd p)-1) \<longleftrightarrow> snd p=fst p+1"
 proof -
  have "((of_nat(fst p)::rat)=of_nat(snd p)-1) \<longleftrightarrow> of_nat(snd p)=(of_nat(fst p)::rat)+1" by linarith
  also have "... \<longleftrightarrow> (of_nat(snd p)::rat)=of_nat(fst p+1)" by (simp add: add.commute)
  also have "... \<longleftrightarrow> snd p=fst p+1" by (simp only: of_nat_eq_iff)
  finally show ?thesis .
 qed
 show ?thesis unfolding one_sided_ratio_def using den casts by (simp add: divide_eq_eq)
qed
lemma one_sided_support_extremal_ratio:
 assumes fin: "finite S" and grade: "\<forall>p\<in>S. fst p<snd p"
 and other: "\<exists>p\<in>S. p\<noteq>(0,1)"
 shows "\<exists>p\<in>S. p\<noteq>(0,1) \<and> 0\<le>one_sided_ratio p \<and> one_sided_ratio p\<le>1 \<and>
 (\<forall>q\<in>S. q\<noteq>(0,1) \<longrightarrow> one_sided_ratio q\<le>one_sided_ratio p)"
proof -
 let ?A="S-{(0,1)}"
 have f: "finite ?A" using fin by simp
 have ne: "?A\<noteq>{}" using other by auto
 have mem: "Max(one_sided_ratio ` ?A)\<in>one_sided_ratio ` ?A"
  by (rule Max_in) (use f ne in auto)
 obtain p where p: "p\<in>?A" and rev: "Max(one_sided_ratio ` ?A)=one_sided_ratio p"
  by (rule imageE[OF mem])
 have max: "one_sided_ratio p=Max(one_sided_ratio ` ?A)" by (rule rev[symmetric])
 have bounds: "0\<le>one_sided_ratio p \<and> one_sided_ratio p\<le>1"
  by (rule one_sided_ratio_bounds) (use p grade in auto)
 have top: "\<forall>q\<in>S. q\<noteq>(0,1) \<longrightarrow> one_sided_ratio q\<le>one_sided_ratio p"
 proof (intro ballI impI)
  fix q assume "q\<in>S" "q\<noteq>(0,1)"
  then have "one_sided_ratio q\<in>one_sided_ratio ` ?A" by auto
  then show "one_sided_ratio q\<le>one_sided_ratio p"
    unfolding max by (rule Max_ge[OF finite_imageI[OF f]])
 qed
 show ?thesis by (rule bexI[where x=p]) (use p bounds top in auto)
qed

lemma one_sided_support_ratio_dichotomy:
 assumes fin: "finite S" and grade: "\<forall>p\<in>S. fst p<snd p"
 and other: "\<exists>p\<in>S. p\<noteq>(0,1)"
 shows "(\<exists>p\<in>S. p\<noteq>(0,1) \<and> snd p=fst p+1) \<or>
 (\<exists>p\<in>S. p\<noteq>(0,1) \<and> one_sided_ratio p<1 \<and>
 (\<forall>q\<in>S. q\<noteq>(0,1) \<longrightarrow> one_sided_ratio q\<le>one_sided_ratio p))"
proof -
 obtain p where p: "p\<in>S" "p\<noteq>(0,1)" "0\<le>one_sided_ratio p" "one_sided_ratio p\<le>1"
 and top: "\<forall>q\<in>S. q\<noteq>(0,1) \<longrightarrow> one_sided_ratio q\<le>one_sided_ratio p"
  using one_sided_support_extremal_ratio[OF fin grade other] by blast
 show ?thesis
 proof (cases "one_sided_ratio p=1")
  case True
  have "snd p=fst p+1" using True one_sided_ratio_eq_one_iff[of p] grade p by auto
  then show ?thesis using p by blast
 next
  case False
  then have "one_sided_ratio p<1" using p(4) by arith
  then show ?thesis using p top by blast
 qed
qed
lemma one_sided_support_supporting_line:
 assumes fin: "finite S" and grade: "\<forall>p\<in>S. fst p<snd p"
 and other: "\<exists>p\<in>S. p\<noteq>(0,1)"
 shows "\<exists>t::rat. \<exists>p\<in>S. p\<noteq>(0,1) \<and> 0\<le>t \<and> t\<le>1 \<and>
 of_nat(fst p)=t*(of_nat(snd p)-1) \<and>
 (\<forall>q\<in>S. of_nat(fst q)\<le>t*(of_nat(snd q)-1))"
proof -
 obtain p where p: "p\<in>S" "p\<noteq>(0,1)" "0\<le>one_sided_ratio p" "one_sided_ratio p\<le>1"
 and top: "\<forall>q\<in>S. q\<noteq>(0,1) \<longrightarrow> one_sided_ratio q\<le>one_sided_ratio p"
  using one_sided_support_extremal_ratio[OF fin grade other] by blast
 have den: "0<(of_nat(snd p)::rat)-1"
   by (rule one_sided_denominator_positive(2)) (use grade p in auto)
 have eq: "of_nat(fst p)=one_sided_ratio p*(of_nat(snd p)-1)"
   using den by (simp add: one_sided_ratio_def)
 have line: "\<forall>q\<in>S. of_nat(fst q)\<le>one_sided_ratio p*(of_nat(snd q)-1)"
 proof (intro ballI)
  fix q assume q: "q\<in>S"
  show "of_nat(fst q)\<le>one_sided_ratio p*(of_nat(snd q)-1)"
  proof (cases "q=(0,1)")
   case True then show ?thesis by simp
  next
   case False
   have d: "0<(of_nat(snd q)::rat)-1"
     by (rule one_sided_denominator_positive(2)) (use grade q False in auto)
   have "one_sided_ratio q\<le>one_sided_ratio p" using top q False by blast
   then show ?thesis using d by (simp add: one_sided_ratio_def divide_le_eq)
  qed
 qed
 show ?thesis
   by (rule exI[where x="one_sided_ratio p"], rule bexI[where x=p]) (use p eq line in auto)
qed
lemma one_sided_support_face_dichotomy:
 assumes fin: "finite S" and grade: "\<forall>p\<in>S. fst p<snd p"
 and other: "\<exists>p\<in>S. p\<noteq>(0,1)"
 shows "(\<exists>p\<in>S. p\<noteq>(0,1) \<and> snd p=fst p+1) \<or>
 (\<exists>t::rat. \<exists>p\<in>S. p\<noteq>(0,1) \<and> 0\<le>t \<and> t<1 \<and>
 of_nat(fst p)=t*(of_nat(snd p)-1) \<and>
 (\<forall>q\<in>S. of_nat(fst q)\<le>t*(of_nat(snd q)-1)))"
proof -
 obtain t p where p: "p\<in>S" "p\<noteq>(0,1)" "0\<le>(t::rat)" "t\<le>1"
 and eq: "of_nat(fst p)=t*(of_nat(snd p)-1)"
 and line: "\<forall>q\<in>S. of_nat(fst q)\<le>t*(of_nat(snd q)-1)"
  using one_sided_support_supporting_line[OF fin grade other] by blast
 show ?thesis
 proof (cases "t=1")
  case True
  have cast: "(of_nat(snd p)::rat)=of_nat(fst p+1)" using eq True by (simp add: algebra_simps)
  have "snd p=fst p+1" using cast by (simp only: of_nat_eq_iff)
  then show ?thesis using p by blast
 next
  case False
  then have "t<1" using p(4) by arith
  then show ?thesis using p eq line by blast
 qed
qed

lemma one_sided_two_point_normal_sign:
 fixes rho sigma :: int and p :: "nat\<times>nat"
 assumes pos: "0<rho+sigma" and grade: "fst p<snd p" and ne: "p\<noteq>(0,1)"
 and weight: "rho*int(fst p)+sigma*int(snd p)=sigma"
 shows "0<rho \<and> sigma\<le>0 \<and> fst p+1<snd p"
proof -
 have j: "1<snd p" by (rule one_sided_denominator_positive(1)[OF grade ne])
 have gap: "fst p+1<snd p"
 proof (rule ccontr)
  assume "\<not>fst p+1<snd p"
  then have eq: "snd p=fst p+1" using grade by arith
  have cast: "int(snd p)=int(fst p)+1" using eq by simp
  have prod: "(rho+sigma)*int(fst p)=0" using weight unfolding cast by (simp add: algebra_simps)
  have "rho+sigma\<noteq>0" using pos by arith
  then have "fst p=0" using prod by simp
  then have "p=(0,1)" using eq by (simp add: prod_eq_iff)
  with ne show False by contradiction
 qed
 have sg: "sigma\<le>0"
 proof (rule ccontr)
  assume "\<not>sigma\<le>0"
  then have sp: "0<sigma" by arith
  have gp: "0<int(snd p)-1-int(fst p)" using gap by arith
  have first: "0\<le>(rho+sigma)*int(fst p)" by (rule mult_nonneg_nonneg) (use pos in auto)
  have second: "0<sigma*(int(snd p)-1-int(fst p))" by (rule mult_pos_pos[OF sp gp])
  have ident: "(rho+sigma)*int(fst p)+sigma*(int(snd p)-1-int(fst p))=0"
   using weight by (simp add: algebra_simps)
  show False using first second ident by arith
 qed
 show ?thesis using pos sg gap by arith
qed
lemma distinguished_ratio_control: "one_sided_ratio (0,1)=0"
 by (simp add: one_sided_ratio_def)
lemma boundary_ratio_control: "one_sided_ratio (1,2)=1"
 by (simp add: one_sided_ratio_def)
lemma vertical_ratio_control: "one_sided_ratio (0,2)=0"
 by (simp add: one_sided_ratio_def)
lemma signed_normal_control:
 "(2::int)+(-1)>0 \<and> (2::int)*1+(-1)*3=(-1)"
 by simp

section \<open>One Sided Grade Basic\<close>

lemma leading_support_subset:
 "biv_support(leading_form rho sigma T)\<subseteq>biv_support(pbw_symbol T)"
 by (auto simp: leading_form_def weighted_component_support)
lemma leading_support_grade_bound:
 assumes "\<forall>u\<in>biv_support(pbw_symbol T). pair_grade u\<le>b"
 shows "\<forall>u\<in>biv_support(leading_form rho sigma T). pair_grade u\<le>b"
 using leading_support_subset assms by blast
lemma pbw_coeff_order_zero_apply_one:
 fixes T :: "complex poly_operator"
 shows "pbw_coeff T i 0=coeff(T 1)i"
 by (simp add: pbw_coeff_def)
lemma nonpositive_grades_apply_one_constant:
 fixes T :: "complex poly_operator"
 assumes T: "T\<in>weyl_algebra" and grades: "\<forall>u\<in>biv_support(pbw_symbol T). pair_grade u\<le>0"
 shows "\<exists>c. T 1=[:c:]"
proof -
 have vanish: "coeff(T 1)i=0" if "0<i" for i
 proof (rule ccontr)
  assume nz: "coeff(T 1)i\<noteq>0"
  have "biv_coeff(pbw_symbol T)i 0\<noteq>0" using nz weyl_symbol_coeff[OF T,of i 0]
    by (simp add: pbw_coeff_order_zero_apply_one)
  then have mem: "(i,0)\<in>biv_support(pbw_symbol T)" by (simp add: biv_support_def)
  have g: "pair_grade(i,0)\<le>0" by (rule bspec[OF grades mem])
  have "int i\<le>0" using g by (simp add: pair_grade_def)
  with that show False by simp
 qed
 have "T 1=[:coeff(T 1)0:]"
  proof (rule poly_eqI)
  fix i show "coeff(T 1)i=coeff[:coeff(T 1)0:]i" using vanish[of i] by (cases i) simp_all
 qed
 then show ?thesis by blast
qed
lemma no_exact_pair_both_nonpositive:
 fixes P Q :: "complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and gp: "\<forall>u\<in>biv_support(pbw_symbol P). pair_grade u\<le>0"
 and gq: "\<forall>u\<in>biv_support(pbw_symbol Q). pair_grade u\<le>0"
 shows "op_comp Q P-op_comp P Q\<noteq>id"
proof
 assume eq: "op_comp Q P-op_comp P Q=id"
 obtain a where a: "P 1=[:a:]" using nonpositive_grades_apply_one_constant[OF P gp] by blast
 obtain b where b: "Q 1=[:b:]" using nonpositive_grades_apply_one_constant[OF Q gq] by blast
 have lp: "poly_linear P" and lq: "poly_linear Q" using P Q by (auto intro: weyl_linear)
 have pc: "P [:c:]=[:c*a:]" for c
 proof -
  have "P(smult c 1)=smult c(P 1)" using lp by (auto simp only: poly_linear_def)
  then show ?thesis using a by simp
 qed
 have qc: "Q [:c:]=[:c*b:]" for c
 proof -
  have "Q(smult c 1)=smult c(Q 1)" using lq by (auto simp only: poly_linear_def)
  then show ?thesis using b by simp
 qed
 have zero: "(op_comp Q P-op_comp P Q)1=0" by (simp add: op_comp_def a b pc qc mult.commute)
 have one: "(op_comp Q P-op_comp P Q)1=1" using eq by simp
 show False using zero one by simp
qed

lemma derivative_one_control: "(y_op::complex poly_operator)1=0"
 by (simp add: y_op_def)
lemma multiply_one_nonconstant_control: "(x_op::complex poly_operator)1\<noteq>[:c:]"
proof
 assume eq: "(x_op::complex poly_operator)1=[:c:]"
 have "coeff((x_op::complex poly_operator)1)1=coeff[:c:]1" by (rule arg_cong[OF eq])
 then show False by (simp add: x_op_def)
qed

section \<open>One Sided Symbol Face Adapters\<close>

text \<open>Symbol and face adapters connecting PBW exponent support pairs to one-sided
weighted leading forms.\<close>

definition one_sided_symbol_coords :: "complex poly_operator \<Rightarrow> (nat\<times>nat) set" where
  "one_sided_symbol_coords T=biv_support (pbw_symbol T)"

lemma one_sided_symbol_coords_strict:
  assumes "\<forall>u\<in>biv_support (pbw_symbol T). pair_grade u<0"
  shows "\<forall>u\<in>one_sided_symbol_coords T. fst u<snd u"
  using assms by (auto simp: one_sided_symbol_coords_def pair_grade_def)

lemma one_sided_symbol_support_face_dichotomy:
  fixes T :: "complex poly_operator"
  assumes grade: "\<forall>u\<in>biv_support (pbw_symbol T). pair_grade u<0"
    and other: "\<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1)"
  shows "(\<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1) \<and> snd u=fst u+1) \<or>
    (\<exists>t::rat. \<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1) \<and>
      0\<le>t \<and> t<1 \<and> of_nat(fst u)=t*(of_nat(snd u)-1) \<and>
      (\<forall>v\<in>biv_support (pbw_symbol T). of_nat(fst v)\<le>t*(of_nat(snd v)-1)))"
proof -
  have strict: "\<forall>u\<in>biv_support (pbw_symbol T). fst u<snd u"
    using grade by (auto simp: pair_grade_def)
  show ?thesis by (rule one_sided_support_face_dichotomy[OF finite_biv_support strict other])
qed

lemma symbol_v_degree_max:
  assumes u: "u\<in>biv_support (pbw_symbol T)"
  shows "v_degree rho sigma T=Max (pair_weight rho sigma ` biv_support (pbw_symbol T))"
  using u by (auto simp: v_degree_def weighted_degree_def)

lemma symbol_weight_le_v_degree:
  assumes u: "u\<in>biv_support (pbw_symbol T)"
  shows "pair_weight rho sigma u\<le>v_degree rho sigma T"
  unfolding symbol_v_degree_max[OF u]
  by (rule Max_ge) (use u in auto)

lemma symbol_maximizer_mem_leading_form:
  assumes u: "u\<in>biv_support (pbw_symbol T)"
    and top: "\<And>v. v\<in>biv_support (pbw_symbol T) \<Longrightarrow>
      pair_weight rho sigma v\<le>pair_weight rho sigma u"
  shows "u\<in>biv_support (leading_form rho sigma T)"
proof -
  have maximum: "Max (pair_weight rho sigma ` biv_support (pbw_symbol T))=pair_weight rho sigma u"
    by (rule Max_eqI) (use u top in auto)
  show ?thesis using u maximum
    by (simp add: leading_form_def weighted_component_support symbol_v_degree_max[OF u])
qed

lemma one_sided_symbol_grade_minus_one_mem_face:
  fixes T :: "complex poly_operator"
  assumes grade: "\<forall>v\<in>biv_support (pbw_symbol T). pair_grade v<0"
    and u: "u\<in>biv_support (pbw_symbol T)" and ug: "pair_grade u=-1"
  shows "u\<in>biv_support (leading_form 1 (-1) T)"
proof (rule symbol_maximizer_mem_leading_form[OF u])
  fix v assume v: "v\<in>biv_support (pbw_symbol T)"
  have "pair_grade v\<le>-1" using grade v by auto
  then show "pair_weight 1 (-1) v\<le>pair_weight 1 (-1) u"
    using ug by (simp add: pair_grade_def pair_weight_def)
qed

lemma leading_form_eq_of_support_eq:
  assumes "biv_support (leading_form rho sigma T)=biv_support (leading_form r s T)"
  shows "leading_form rho sigma T=leading_form r s T"
proof (rule biv_eqI)
  fix i j
  have members: "((i,j)\<in>biv_support (leading_form rho sigma T)) =
    ((i,j)\<in>biv_support (leading_form r s T))"
    using assms by simp
  have nonzero: "(biv_coeff (leading_form rho sigma T) i j\<noteq>0) =
    (biv_coeff (leading_form r s T) i j\<noteq>0)"
    using members by (simp only: biv_support_def mem_Collect_eq fst_conv snd_conv)
  show "biv_coeff (leading_form rho sigma T) i j=biv_coeff (leading_form r s T) i j"
    using nonzero by (auto simp only: leading_form_def weighted_component_coeff
      split: if_splits)
qed

lemma leading_form_degree_of_y_term:
  assumes "(0,1)\<in>biv_support (leading_form (int ell) (-int d) T)"
  shows "v_degree (int ell) (-int d) T=-int d"
  using assms by (simp add: leading_form_def weighted_component_support pair_weight_def)

lemma leading_form_degree_of_x_term:
  assumes "(1,0)\<in>biv_support (leading_form (int ell) (-int d) T)"
  shows "v_degree (int ell) (-int d) T=int ell"
  using assms by (simp add: leading_form_def weighted_component_support pair_weight_def)

lemma positive_grade_positive_crossing_weight:
  fixes rho sigma :: int
  assumes rho: "0<rho" and sum: "0<rho+sigma" and grade: "0<pair_grade u"
  shows "0<pair_weight rho sigma u"
proof -
  have gap: "0<int(fst u)-int(snd u)" using grade by (simp add: pair_grade_def)
  have first: "0<rho*(int(fst u)-int(snd u))" by (rule mult_pos_pos[OF rho gap])
  have rest: "0\<le>(rho+sigma)*int(snd u)" by (rule mult_nonneg_nonneg) (use sum in auto)
  have weight: "pair_weight rho sigma u=rho*(int(fst u)-int(snd u))+(rho+sigma)*int(snd u)"
    by (simp add: pair_weight_def algebra_simps)
  show ?thesis using first rest by (simp add: weight)
qed

lemma positive_grade_forces_positive_crossing_v_degree:
  fixes T :: "complex poly_operator"
  assumes rho: "0<rho" and sum: "0<rho+sigma"
    and positive: "\<exists>u\<in>biv_support (pbw_symbol T). 0<pair_grade u"
  shows "0<v_degree rho sigma T"
proof -
  obtain u where u: "u\<in>biv_support (pbw_symbol T)" and grade: "0<pair_grade u"
    using positive by blast
  have "0<pair_weight rho sigma u"
    by (rule positive_grade_positive_crossing_weight[OF rho sum grade])
  also have "pair_weight rho sigma u\<le>v_degree rho sigma T"
    by (rule symbol_weight_le_v_degree[OF u])
  finally show ?thesis .
qed

lemma one_sided_symbol_face_normal_sign:
  fixes T :: "complex poly_operator" and rho sigma :: int
  assumes strict: "\<forall>u\<in>biv_support (pbw_symbol T). pair_grade u<0"
    and sum: "0<rho+sigma"
    and gen: "(0,1)\<in>biv_support (leading_form rho sigma T)"
    and u: "u\<in>biv_support (leading_form rho sigma T)" and ne: "u\<noteq>(0,1)"
  shows "0<rho \<and> sigma\<le>0 \<and> fst u+1<snd u"
proof -
  have full: "u\<in>biv_support (pbw_symbol T)" using leading_support_subset u by blast
  have grade: "fst u<snd u" using strict full by (auto simp: pair_grade_def)
  have gen_weight: "sigma=v_degree rho sigma T"
    using gen by (simp add: leading_form_def weighted_component_support pair_weight_def)
  have u_weight: "pair_weight rho sigma u=v_degree rho sigma T"
    using u by (simp add: leading_form_def weighted_component_support)
  have weight: "rho*int(fst u)+sigma*int(snd u)=sigma"
    using u_weight gen_weight by (simp add: pair_weight_def mult.commute)
  show ?thesis by (rule one_sided_two_point_normal_sign[OF sum grade ne weight])
qed

section \<open>One Sided Diagonal Vertex\<close>

definition diagonal_vertex_weight :: "nat \<Rightarrow> nat\<times>nat \<Rightarrow> int" where
  "diagonal_vertex_weight N p = int N*int(fst p)+(1-int N)*int(snd p)"

lemma diagonal_vertex_weight_grade:
  "diagonal_vertex_weight N p = int N*(int(fst p)-int(snd p))+int(snd p)"
  by (simp add: diagonal_vertex_weight_def algebra_simps)

lemma diagonal_vertex_weight_pair_weight:
  "diagonal_vertex_weight N p = pair_weight (int N) (1-int N) p"
  by (simp add: diagonal_vertex_weight_def pair_weight_def mult.commute)

lemma one_sided_maximal_diagonal_exposed_of_bound:
  fixes S :: "(nat\<times>nat) set"
  assumes side: "\<forall>q\<in>S. fst q\<le>snd q"
    and member: "p\<in>S" and diagonal: "fst p=snd p"
    and maximal: "\<forall>q\<in>S. fst q=snd q \<longrightarrow> snd q\<le>snd p"
    and bound: "\<forall>q\<in>S. snd q<N"
  shows "\<forall>q\<in>S. q\<noteq>p \<longrightarrow> diagonal_vertex_weight N q<diagonal_vertex_weight N p"
proof (intro ballI impI)
  fix q assume q: "q\<in>S" and distinct: "q\<noteq>p"
  have qbound: "int(snd q)<int N" using bound q by auto
  have qside: "fst q\<le>snd q" using side q by blast
  have pweight: "diagonal_vertex_weight N p=int(snd p)"
    by (simp add: diagonal_vertex_weight_grade diagonal)
  show "diagonal_vertex_weight N q<diagonal_vertex_weight N p"
  proof (cases "fst q=snd q")
    case True
    have smaller: "snd q<snd p"
    proof -
      have le: "snd q\<le>snd p" using maximal q True by blast
      have neq: "snd q\<noteq>snd p"
        using distinct diagonal True by (auto simp: prod_eq_iff)
      show ?thesis using le neq by arith
    qed
    show ?thesis using smaller
      by (simp add: diagonal_vertex_weight_grade True diagonal)
  next
    case False
    have gap: "int(fst q)-int(snd q)\<le>-1" using qside False by arith
    have product: "int N*(int(fst q)-int(snd q))\<le> -int N"
      using mult_left_mono[OF gap, of "int N"] by simp
    have "diagonal_vertex_weight N q<0"
      using product qbound by (simp only: diagonal_vertex_weight_grade; arith)
    then show ?thesis using pweight by arith
  qed
qed

lemma one_sided_maximal_diagonal_exposed:
  fixes S :: "(nat\<times>nat) set"
  assumes finite: "finite S" and side: "\<forall>q\<in>S. fst q\<le>snd q"
    and member: "p\<in>S" and diagonal: "fst p=snd p"
    and maximal: "\<forall>q\<in>S. fst q=snd q \<longrightarrow> snd q\<le>snd p"
  shows "\<exists>N::nat. 0<N \<and>
    (\<forall>q\<in>S. q\<noteq>p \<longrightarrow> diagonal_vertex_weight N q<diagonal_vertex_weight N p)"
proof -
  let ?M = "Max (snd ` S)"
  have bound: "\<forall>q\<in>S. snd q<Suc ?M"
  proof (intro ballI)
    fix q assume q: "q\<in>S"
    have "snd q\<le>?M" by (rule Max_ge) (use finite q in auto)
    then show "snd q<Suc ?M" by simp
  qed
  have exposed: "\<forall>q\<in>S. q\<noteq>p \<longrightarrow>
    diagonal_vertex_weight (Suc ?M) q<diagonal_vertex_weight (Suc ?M) p"
    by (rule one_sided_maximal_diagonal_exposed_of_bound[OF side member diagonal maximal bound])
  show ?thesis by (rule exI[of _ "Suc ?M"]) (use exposed in auto)
qed

lemma positive_grade_at_diagonal_normal_max:
  fixes S :: "(nat\<times>nat) set"
  assumes finite: "finite S" and bound: "\<forall>q\<in>S. snd q<N"
    and positive: "\<exists>q\<in>S. snd q<fst q"
  shows "\<exists>p\<in>S. snd p<fst p \<and>
    (\<forall>q\<in>S. diagonal_vertex_weight N q\<le>diagonal_vertex_weight N p)"
proof -
  obtain q0 where q0: "q0\<in>S" and qgrade: "snd q0<fst q0" using positive by blast
  have finite_weights: "finite (diagonal_vertex_weight N ` S)" using finite by simp
  have nonempty_weights: "diagonal_vertex_weight N ` S\<noteq>{}" using q0 by auto
  have attained: "Max (diagonal_vertex_weight N ` S)\<in>diagonal_vertex_weight N ` S"
    by (rule Max_in[OF finite_weights nonempty_weights])
  obtain p where p: "p\<in>S"
    and pmax: "diagonal_vertex_weight N p=Max (diagonal_vertex_weight N ` S)"
    using attained by auto
  have maximal: "\<forall>q\<in>S. diagonal_vertex_weight N q\<le>diagonal_vertex_weight N p"
  proof (intro ballI)
    fix q assume q: "q\<in>S"
    show "diagonal_vertex_weight N q\<le>diagonal_vertex_weight N p"
      unfolding pmax by (rule Max_ge[OF finite_weights]) (use q in auto)
  qed
  have ppositive: "snd p<fst p"
  proof (rule ccontr)
    assume negative: "\<not>snd p<fst p"
    have pgap: "int(fst p)-int(snd p)\<le>0" using negative by arith
    have pproduct: "int N*(int(fst p)-int(snd p))\<le>0"
      using mult_left_mono[OF pgap, of "int N"] by simp
    have pbound: "int(snd p)<int N" using bound p by auto
    have pweight: "diagonal_vertex_weight N p<int N"
      using pproduct pbound by (simp only: diagonal_vertex_weight_grade; arith)
    have qgap: "1\<le>int(fst q0)-int(snd q0)" using qgrade by arith
    have qproduct: "int N\<le>int N*(int(fst q0)-int(snd q0))"
      using mult_left_mono[OF qgap, of "int N"] by simp
    have qweight: "int N\<le>diagonal_vertex_weight N q0"
      using qproduct by (simp only: diagonal_vertex_weight_grade; arith)
    have comparison: "diagonal_vertex_weight N q0\<le>diagonal_vertex_weight N p"
      using maximal q0 by blast
    show False using pweight qweight comparison by arith
  qed
  show ?thesis using p ppositive maximal by blast
qed

section \<open>One Sided Generator Extraction\<close>

lemma poisson_coeff_zero:
  fixes p q :: "complex bivariate"
  shows "biv_coeff (biv_poisson p q) 0 0=
    biv_coeff p 0 1*biv_coeff q 1 0-biv_coeff p 1 0*biv_coeff q 0 1"
proof -
  have constant_product: "biv_coeff (a*b) 0 0=biv_coeff a 0 0*biv_coeff b 0 0"
    for a b :: "complex bivariate"
    by (simp add: biv_coeff_def coeff_mult_0)
  show ?thesis by (simp add: biv_poisson_def constant_product biv_dy_coeff biv_dx_coeff)
qed

lemma poisson_first_neg_second:
  "biv_poisson R (-F)=biv_poisson F R"
  for R F :: "complex bivariate"
proof -
  have negative_coefficient: "biv_coeff (-p) i j=-biv_coeff p i j"
    for p :: "complex bivariate" and i j
    by (simp add: biv_coeff_def)
  have dx_neg: "biv_dx (-p)=-biv_dx p" for p :: "complex bivariate"
    by (rule biv_eqI) (simp only: biv_dx_coeff negative_coefficient; simp)
  have dy_neg: "biv_dy (-p)=-biv_dy p" for p :: "complex bivariate"
    by (rule biv_eqI) (simp only: biv_dy_coeff negative_coefficient; simp)
  show ?thesis by (simp add: biv_poisson_def dx_neg dy_neg algebra_simps)
qed

lemma poisson_eq_one_forces_mate_position_term:
  fixes p q :: "complex bivariate"
  assumes ell: "0<ell"
    and homogeneous: "\<forall>u\<in>biv_support p. pair_weight (int ell) (-int d) u=-int d"
    and bracket: "biv_poisson p q=1"
  shows "(1,0)\<in>biv_support q"
proof -
  have not_x: "(1,0)\<notin>biv_support p"
    using homogeneous ell by (auto simp: pair_weight_def)
  have zero_x: "biv_coeff p 1 0=0" using not_x by (simp add: biv_support_def)
  have constant_coefficient: "biv_coeff (biv_poisson p q) 0 0=1"
    using bracket by (simp add: biv_coeff_def)
  have nonzero_x: "biv_coeff q 1 0\<noteq>0"
    using constant_coefficient by (simp only: poisson_coeff_zero zero_x; auto)
  show ?thesis using nonzero_x by (simp add: biv_support_def)
qed

lemma one_sided_leading_bracket_one_forces_generator:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and side: "\<forall>u\<in>biv_support (pbw_symbol P). pair_grade u\<le>0"
    and bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
  shows "(0,1)\<in>biv_support (leading_form rho sigma P) \<and>
    (0,1)\<in>biv_support (pbw_symbol P)"
proof -
  have not_x: "(1,0)\<notin>biv_support (leading_form rho sigma P)"
  proof
    assume member: "(1,0)\<in>biv_support (leading_form rho sigma P)"
    have full: "(1,0)\<in>biv_support (pbw_symbol P)"
      using member leading_support_subset[of rho sigma P] by blast
    have "pair_grade (1,0)\<le>0" using side full by blast
    then show False by (simp add: pair_grade_def)
  qed
  have zero_x: "biv_coeff (leading_form rho sigma P) 1 0=0"
    using not_x by (simp add: biv_support_def)
  have constant_coefficient:
    "biv_coeff (biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)) 0 0=1"
    using bracket by (simp add: biv_coeff_def)
  have nonzero_y: "biv_coeff (leading_form rho sigma P) 0 1\<noteq>0"
    using constant_coefficient by (simp only: poisson_coeff_zero zero_x; auto)
  have y: "(0,1)\<in>biv_support (leading_form rho sigma P)"
    using nonzero_y by (simp add: biv_support_def)
  show ?thesis using y leading_support_subset by blast
qed

section \<open>One Sided Integer Face\<close>

text \<open>Clearing positive denominators on a rational supporting line to obtain an
integer-weighted supporting face for a one-sided Newton polygon.\<close>

lemma one_sided_symbol_strict_line_to_integer_face:
  fixes T :: "complex poly_operator" and t :: rat
  assumes gen: "(0,1)\<in>biv_support (pbw_symbol T)"
    and u: "u\<in>biv_support (pbw_symbol T)" and ne: "u\<noteq>(0,1)"
    and less: "t<1"
    and on_line: "of_nat(fst u)=t*(of_nat(snd u)-1)"
    and line: "\<forall>v\<in>biv_support (pbw_symbol T).
      of_nat(fst v)\<le>t*(of_nat(snd v)-1)"
  shows "\<exists>rho sigma::int. 0<rho+sigma \<and>
    (0,1)\<in>biv_support (leading_form rho sigma T) \<and>
    u\<in>biv_support (leading_form rho sigma T)"
proof -
  obtain a b where quotient: "quotient_of t=(a,b)" by (cases "quotient_of t") auto
  have b_positive: "0<b" by (rule quotient_of_denom_pos[OF quotient])
  have b_rat_positive: "0<(of_int b::rat)" using b_positive by simp
  have t_quotient: "t=of_int a/of_int b" by (rule quotient_of_div[OF quotient])
  have bt: "(of_int b::rat)*t=of_int a"
    using b_positive by (simp add: t_quotient)
  have a_less_b_rat: "(of_int a::rat)<of_int b"
    using less b_positive by (simp add: t_quotient divide_less_eq)
  have a_less_b: "a<b" using a_less_b_rat by simp
  have positive_sum: "0<b+(-a)" using a_less_b by arith
  have integer_line: "b*int(fst v)\<le>a*(int(snd v)-1)"
    if v: "v\<in>biv_support (pbw_symbol T)" for v
  proof -
    have scaled: "(of_int b::rat)*of_nat(fst v)\<le>of_int b*(t*(of_nat(snd v)-1))"
      by (rule mult_left_mono) (use line v b_rat_positive in auto)
    have rational_line: "(of_int b::rat)*of_nat(fst v)\<le>of_int a*(of_nat(snd v)-1)"
      using scaled by (simp only: mult.assoc[symmetric] bt)
    have cast: "(of_int (b*int(fst v))::rat)\<le>of_int (a*(int(snd v)-1))"
      using rational_line by simp
    show ?thesis using cast by (simp only: of_int_le_iff)
  qed
  have integer_on_line: "b*int(fst u)=a*(int(snd u)-1)"
  proof -
    have scaled: "(of_int b::rat)*of_nat(fst u)=of_int b*(t*(of_nat(snd u)-1))"
      using on_line by simp
    have rational_eq: "(of_int b::rat)*of_nat(fst u)=of_int a*(of_nat(snd u)-1)"
      using scaled by (simp only: mult.assoc[symmetric] bt)
    have cast: "(of_int (b*int(fst u))::rat)=of_int (a*(int(snd u)-1))"
      using rational_eq by simp
    show ?thesis using cast by (simp only: of_int_eq_iff)
  qed
  have bounds: "pair_weight b (-a) v\<le>-a"
    if "v\<in>biv_support (pbw_symbol T)" for v
    using integer_line[OF that] by (simp add: pair_weight_def algebra_simps)
  have u_weight: "pair_weight b (-a) u=-a"
    using integer_on_line by (simp add: pair_weight_def algebra_simps)
  have gen_face: "(0,1)\<in>biv_support (leading_form b (-a) T)"
    by (rule symbol_maximizer_mem_leading_form[OF gen])
      (use bounds in \<open>simp add: pair_weight_def\<close>)
  have u_face: "u\<in>biv_support (leading_form b (-a) T)"
    by (rule symbol_maximizer_mem_leading_form[OF u]) (use bounds u_weight in auto)
  show ?thesis using positive_sum gen_face u_face by blast
qed

lemma one_sided_symbol_face_dispatch:
  fixes T :: "complex poly_operator"
  assumes grade: "\<forall>u\<in>biv_support (pbw_symbol T). pair_grade u<0"
    and gen: "(0,1)\<in>biv_support (pbw_symbol T)"
    and other: "\<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1)"
  shows "(\<exists>u\<in>biv_support (leading_form 1 (-1) T). u\<noteq>(0,1) \<and>
      (0,1)\<in>biv_support (leading_form 1 (-1) T)) \<or>
    (\<exists>rho sigma::int. 0<rho+sigma \<and>
      (0,1)\<in>biv_support (leading_form rho sigma T) \<and>
      (\<exists>u\<in>biv_support (leading_form rho sigma T). u\<noteq>(0,1)))"
proof -
  note alternatives = one_sided_symbol_support_face_dichotomy[OF grade other]
  then show ?thesis
  proof
    assume boundary: "\<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1) \<and> snd u=fst u+1"
    obtain u where u: "u\<in>biv_support (pbw_symbol T)" and ne: "u\<noteq>(0,1)"
      and boundary_eq: "snd u=fst u+1" using boundary by blast
    have ug: "pair_grade u=-1" by (simp add: pair_grade_def boundary_eq)
    have u_face: "u\<in>biv_support (leading_form 1 (-1) T)"
      by (rule one_sided_symbol_grade_minus_one_mem_face[OF grade u ug])
    have gen_grade: "pair_grade (0,1)=-1" by (simp add: pair_grade_def)
    have gen_face: "(0,1)\<in>biv_support (leading_form 1 (-1) T)"
      by (rule one_sided_symbol_grade_minus_one_mem_face[OF grade gen gen_grade])
    show ?thesis using u_face ne gen_face by blast
  next
    assume strict: "\<exists>t::rat. \<exists>u\<in>biv_support (pbw_symbol T). u\<noteq>(0,1) \<and>
      0\<le>t \<and> t<1 \<and> of_nat(fst u)=t*(of_nat(snd u)-1) \<and>
      (\<forall>v\<in>biv_support (pbw_symbol T). of_nat(fst v)\<le>t*(of_nat(snd v)-1))"
    obtain t u where u: "u\<in>biv_support (pbw_symbol T)" and ne: "u\<noteq>(0,1)"
      and less: "(t::rat)<1" and on_line: "of_nat(fst u)=t*(of_nat(snd u)-1)"
      and line: "\<forall>v\<in>biv_support (pbw_symbol T). of_nat(fst v)\<le>t*(of_nat(snd v)-1)"
      using strict by blast
    obtain rho sigma where sum: "0<rho+sigma"
      and gen_face: "(0,1)\<in>biv_support (leading_form rho sigma T)"
      and u_face: "u\<in>biv_support (leading_form rho sigma T)"
      using one_sided_symbol_strict_line_to_integer_face[OF gen u ne less on_line line] by blast
    show ?thesis using sum gen_face u_face ne by blast
  qed
qed

end
