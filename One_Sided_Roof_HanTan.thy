theory One_Sided_Roof_HanTan
  imports Newton_Roof_Cones Weyl_Symbol_Contractions Crossing_Base_Exclusions
    One_Sided_Face_Adapters Exact_Grade_Commutators Poisson_Bracket_Structure
begin

text \<open>One-sided roof exposure and zero exclusion, crossing and diagonal normalizations,
and Han-Tan top-grade face exclusion.\<close>

section \<open>One Sided Roof Exposure\<close>

definition exponent_total :: "nat\<times>nat \<Rightarrow> nat" where
  "exponent_total d=fst d+snd d"

lemma roof_exposing_weight:
  "pair_weight (N+1) (1-N) d=N*pair_grade d+int(exponent_total d)"
  by (simp add: pair_weight_def pair_grade_def exponent_total_def algebra_simps)

lemma exists_positive_grade_exponent_in_integerPositiveNewtonRoof:
  fixes T::"complex poly_operator"
  assumes positive: "\<exists>d\<in>biv_support (pbw_symbol T). 0<pair_grade d"
  shows "\<exists>d\<in>biv_support (pbw_symbol T). 0<pair_grade d \<and>
    exponent_point d\<in>integer_positive_newton_roof T"
proof -
  let ?S = "biv_support (pbw_symbol T)"
  let ?g = "Max (pair_grade ` ?S)"
  obtain dpos where dpos: "dpos\<in>?S" and pos: "0<pair_grade dpos" using positive by blast
  have finiteS: "finite ?S" by simp
  have grade_mem: "?g\<in>pair_grade ` ?S"
    by (rule Max_in) (use finiteS dpos in auto)
  obtain dg where dg: "dg\<in>?S" and dgg: "pair_grade dg=?g" using grade_mem by auto
  have grade_max: "\<And>e. e\<in>?S \<Longrightarrow> pair_grade e\<le>?g"
    by (rule Max_ge) (use finiteS in auto)
  have gpos: "0<?g" using pos grade_max[OF dpos] by arith
  let ?Sg = "{e\<in>?S. pair_grade e=?g}"
  have finiteSg: "finite ?Sg" using finiteS by simp
  have dgSg: "dg\<in>?Sg" using dg dgg by simp
  have nonemptySg: "?Sg\<noteq>{}" using dgSg by blast
  have total_mem: "Max (exponent_total ` ?Sg)\<in>exponent_total ` ?Sg"
    by (rule Max_in) (use finiteSg nonemptySg in auto)
  obtain d where dSg: "d\<in>?Sg" and dtotal: "exponent_total d=Max (exponent_total ` ?Sg)"
    using total_mem by auto
  have dS: "d\<in>?S" and dg: "pair_grade d=?g" using dSg by auto
  have total_max: "\<And>e. e\<in>?Sg \<Longrightarrow> exponent_total e\<le>exponent_total d"
    unfolding dtotal by (rule Max_ge) (use finiteSg in auto)
  let ?M = "Max (exponent_total ` ?S)"
  let ?N = "int ?M+1"
  have total_bound: "\<And>e. e\<in>?S \<Longrightarrow> exponent_total e\<le>?M"
    by (rule Max_ge) (use finiteS in auto)
  have Nnonneg: "0\<le>?N" by simp
  have max_weight: "\<And>e. e\<in>?S \<Longrightarrow>
    pair_weight (?N+1) (1-?N) e\<le>pair_weight (?N+1) (1-?N) d"
  proof -
    fix e assume e: "e\<in>?S"
    show "pair_weight (?N+1) (1-?N) e\<le>pair_weight (?N+1) (1-?N) d"
    proof (cases "pair_grade e=?g")
      case True
      have "exponent_total e\<le>exponent_total d" by (rule total_max) (use e True in auto)
      then show ?thesis by (simp only: roof_exposing_weight True dg; simp)
    next
      case False
      have gap: "pair_grade e\<le>?g-1" using grade_max[OF e] False by arith
      have mul: "?N*pair_grade e\<le>?N*(?g-1)" by (rule mult_left_mono[OF gap Nnonneg])
      have total: "int(exponent_total e)\<le>int ?M" using total_bound[OF e] by simp
      have strict: "?N*(?g-1)+int ?M<?N*?g" by (simp add: algebra_simps)
      have "?N*pair_grade e+int(exponent_total e)<?N*?g" using mul total strict by arith
      then show ?thesis by (simp only: roof_exposing_weight dg; arith)
    qed
  qed
  have face: "d\<in>biv_support (leading_form (?N+1) (1-?N) T)"
    by (rule symbol_maximizer_mem_leading_form[OF dS max_weight])
  have point: "exponent_point d\<in>convex hull
    (exponent_point ` biv_support (leading_form (?N+1) (1-?N) T))"
    by (rule hull_inc) (use face in auto)
  have roof: "exponent_point d\<in>integer_positive_newton_roof T"
    unfolding integer_positive_newton_roof_def
    by (intro CollectI exI[of _ "?N+1"] exI[of _ "1-?N"] conjI) (use point in auto)
  show ?thesis
  proof (rule bexI[where x=d], intro conjI)
    show "0<pair_grade d" using dg gpos by simp
    show "exponent_point d\<in>integer_positive_newton_roof T" by (rule roof)
    show "d\<in>?S" by (rule dS)
  qed
qed

section \<open>One Sided Roof Zero\<close>

lemma positive_scalar_cone_contains:
  "S\<subseteq>positive_scalar_cone S"
  by (simp only: positive_scalar_cone_eq_cone_hull hull_subset)

lemma no_exact_pair_all_positive_integer_leading_brackets_zero:
  fixes P Q::"complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and pnonconstant: "\<exists>d\<in>biv_support (pbw_symbol P). d\<noteq>(0,0)"
    and qnonconstant: "\<exists>d\<in>biv_support (pbw_symbol Q). d\<noteq>(0,0)"
    and pscalar: "(0,0)\<notin>biv_support (pbw_symbol P)" and qscalar: "(0,0)\<notin>biv_support (pbw_symbol Q)"
    and pside: "\<forall>d\<in>biv_support (pbw_symbol P). pair_grade d\<le>0"
    and exact: "op_comp Q P-op_comp P Q=id"
    and bracket:
      "\<And>rho sigma::int. 0<rho+sigma \<Longrightarrow> biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0"
  shows False
proof -
  have reverse:
    "\<And>rho sigma::int. 0<rho+sigma \<Longrightarrow> biv_poisson (leading_form rho sigma P) (leading_form rho sigma Q)=0"
  proof -
    fix rho sigma::int assume sum: "0<rho+sigma"
    have anti:
      "biv_poisson (leading_form rho sigma P) (leading_form rho sigma Q)= -biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)"
      by (simp add: biv_poisson_def algebra_simps)
    show "biv_poisson (leading_form rho sigma P) (leading_form rho sigma Q)=0"
      by (simp add: anti bracket[OF sum])
  qed
  have cones:
    "positive_scalar_cone (integer_positive_newton_roof P)=positive_scalar_cone (integer_positive_newton_roof Q)"
    by (rule integerPositiveNewtonRoof_cones_equal_of_zeroBracket_and_scalarFree[OF P Q pnonconstant qnonconstant pscalar qscalar reverse])
  have bound: "positive_scalar_cone (integer_positive_newton_roof P)\<subseteq>{z::real\<times>real. fst z\<le>snd z}"
    by (rule integerPositiveNewtonRoof_cone_grade_nonpositive[OF P pside])
  have qside: "\<forall>d\<in>biv_support (pbw_symbol Q). pair_grade d\<le>0"
  proof (rule ccontr)
    assume "\<not>(\<forall>d\<in>biv_support (pbw_symbol Q). pair_grade d\<le>0)"
    then have pos: "\<exists>d\<in>biv_support (pbw_symbol Q). 0<pair_grade d"
      by (simp only: Ball_def Bex_def not_all not_imp not_le)
    obtain d where ds: "d\<in>biv_support (pbw_symbol Q)" and dp: "0<pair_grade d"
      and dr: "exponent_point d\<in>integer_positive_newton_roof Q"
      using exists_positive_grade_exponent_in_integerPositiveNewtonRoof[OF pos] by blast
    have dc: "exponent_point d\<in>positive_scalar_cone (integer_positive_newton_roof Q)"
      using positive_scalar_cone_contains dr by blast
    have le: "fst (exponent_point d)\<le>snd (exponent_point d)" using dc cones bound by blast
    have "snd d<fst d" using dp by (simp add: pair_grade_def)
    then have "snd (exponent_point d)<fst (exponent_point d)" by (simp add: exponent_point_def)
    then show False using le by arith
  qed
  show False using no_exact_pair_both_nonpositive[OF P Q pside qside] exact by blast
qed

lemma exists_integer_positive_direction_leading_bracket_one:
  fixes P Q::"complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and pnonconstant: "\<exists>d\<in>biv_support (pbw_symbol P). d\<noteq>(0,0)"
    and qnonconstant: "\<exists>d\<in>biv_support (pbw_symbol Q). d\<noteq>(0,0)"
    and pscalar: "(0,0)\<notin>biv_support (pbw_symbol P)" and qscalar: "(0,0)\<notin>biv_support (pbw_symbol Q)"
    and pside: "\<forall>d\<in>biv_support (pbw_symbol P). pair_grade d\<le>0"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "\<exists>rho sigma::int. 0<rho+sigma \<and> biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
proof (rule ccontr)
  assume no: "\<not>(\<exists>rho sigma::int. 0<rho+sigma \<and> biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1)"
  have zero:
    "\<And>rho sigma::int. 0<rho+sigma \<Longrightarrow> biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0"
    using exactPair_leadingPoisson_zero_or_one[OF P Q _ exact] no by blast
  show False
    by (rule no_exact_pair_all_positive_integer_leading_brackets_zero[OF P Q pnonconstant qnonconstant pscalar qscalar pside exact zero])
qed

lemma support_cone_grade_nonpositive:
  assumes side: "\<forall>d\<in>biv_support p. pair_grade d\<le>0"
  shows "positive_scalar_cone (convex hull (exponent_point ` biv_support p))\<subseteq>{z::real\<times>real. fst z\<le>snd z}"
proof (rule positiveScalarCone_subset_nonpositive_halfspace, rule hull_minimal)
  show "exponent_point ` biv_support p\<subseteq>{z::real\<times>real. fst z\<le>snd z}"
    using side exponent_point_grade_nonpositive by auto
  show "convex {z::real\<times>real. fst z\<le>snd z}" by (rule convex_nonpositive_grade_halfspace)
qed

lemma poisson_ne_zero_of_homogeneous_faces_grade_separated:
  fixes rho sigma degreeP degreeQ::int and p q::"complex bivariate"
  assumes nonzero: "rho\<noteq>0 \<or> sigma\<noteq>0"
    and phom: "\<And>d. d\<in>biv_support p \<Longrightarrow> pair_weight rho sigma d=degreeP"
    and qhom: "\<And>e. e\<in>biv_support q \<Longrightarrow> pair_weight rho sigma e=degreeQ"
    and pnonconstant: "\<exists>d\<in>biv_support p. d\<noteq>(0,0)"
    and qnonconstant: "\<exists>e\<in>biv_support q. e\<noteq>(0,0)"
    and p: "p\<noteq>0" and q: "q\<noteq>0"
    and pside: "\<forall>d\<in>biv_support p. pair_grade d\<le>0"
    and qpositive: "\<exists>e\<in>biv_support q. 0<pair_grade e"
  shows "biv_poisson p q\<noteq>0"
proof
  assume bracket: "biv_poisson p q=0"
  have cones: "positive_scalar_cone (convex hull (exponent_point ` biv_support p))=
    positive_scalar_cone (convex hull (exponent_point ` biv_support q))"
    by (rule poisson_homogeneous_support_cones_equal[OF nonzero phom qhom pnonconstant qnonconstant p q bracket])
  obtain e where e: "e\<in>biv_support q" and ep: "0<pair_grade e" using qpositive by blast
  have eh: "exponent_point e\<in>convex hull (exponent_point ` biv_support q)"
    by (rule hull_inc) (use e in auto)
  have ec: "exponent_point e\<in>positive_scalar_cone (convex hull (exponent_point ` biv_support q))"
    using positive_scalar_cone_contains eh by blast
  have bound:
    "positive_scalar_cone (convex hull (exponent_point ` biv_support p))\<subseteq>{z::real\<times>real. fst z\<le>snd z}"
    by (rule support_cone_grade_nonpositive[OF pside])
  have le: "fst (exponent_point e)\<le>snd (exponent_point e)" using bound cones ec by blast
  have "snd e<fst e" using ep by (simp add: pair_grade_def)
  then have "snd (exponent_point e)<fst (exponent_point e)" by (simp add: exponent_point_def)
  then show False using le by arith
qed

section \<open>One Sided Crossing Normalization\<close>

lemma global_leading_support_positive_scale:
 fixes T::"complex poly_operator" and c rho sigma::int
 assumes c: "0<c"
 shows "biv_support(leading_form (c*rho) (c*sigma) T)=biv_support(leading_form rho sigma T)"
proof (cases "biv_support(pbw_symbol T)={}")
 case True
 then show ?thesis by (simp add: leading_form_def weighted_component_support)
next
 case False
 have scaled: "pair_weight (c*rho) (c*sigma) u=c*pair_weight rho sigma u" for u
   by (simp add: pair_weight_def algebra_simps)
 have maximal: "u\<in>biv_support(leading_form r s T) \<longleftrightarrow>
   u\<in>biv_support(pbw_symbol T) \<and> (\<forall>v\<in>biv_support(pbw_symbol T). pair_weight r s v\<le>pair_weight r s u)" for r s u
 proof
   assume member: "u\<in>biv_support(leading_form r s T)"
   have full: "u\<in>biv_support(pbw_symbol T)" and weight: "pair_weight r s u=v_degree r s T"
     using member by (simp_all add: leading_form_def weighted_component_support)
   have bound: "pair_weight r s v\<le>pair_weight r s u" if "v\<in>biv_support(pbw_symbol T)" for v
     using symbol_weight_le_v_degree[where rho=r and sigma=s, OF that]
     by (simp only: weight)
   show "u\<in>biv_support(pbw_symbol T) \<and> (\<forall>v\<in>biv_support(pbw_symbol T). pair_weight r s v\<le>pair_weight r s u)"
     using full bound by auto
 next
   assume "u\<in>biv_support(pbw_symbol T) \<and> (\<forall>v\<in>biv_support(pbw_symbol T). pair_weight r s v\<le>pair_weight r s u)"
   then show "u\<in>biv_support(leading_form r s T)" by (intro symbol_maximizer_mem_leading_form) auto
 qed
 show ?thesis by (rule set_eqI) (simp only: maximal scaled mult_le_cancel_left_pos[OF c])
qed

lemma crossing_pair_coprime_nat_normal:
 fixes P Q::"complex poly_operator" and rho sigma::int
 assumes rho: "0<rho" and sigma: "sigma\<le>0" and sum: "0<rho+sigma"
 shows "\<exists>ell d::nat. 0<ell \<and> d<ell \<and> coprime ell d \<and>
 biv_support(leading_form rho sigma P)=biv_support(leading_form (int ell) (-int d) P) \<and>
 biv_support(leading_form rho sigma Q)=biv_support(leading_form (int ell) (-int d) Q)"
proof -
 let ?a="nat rho" let ?b="nat(-sigma)" let ?g="gcd ?a ?b"
 have a: "int ?a=rho" and b: "int ?b= -sigma" using rho sigma by simp_all
 have ap: "0<?a" using rho by simp
 have bp: "?b<?a" using sum a b by arith
 have gp: "0<?g" using ap by simp
 let ?ell="?a div ?g" let ?d="?b div ?g"
 have aa: "?g*?ell=?a" by (simp add: dvd_mult_div_cancel gcd_dvd1)
 have bb: "?g*?d=?b" by (simp add: dvd_mult_div_cancel gcd_dvd2)
 have ell: "0<?ell" using aa ap by (cases "?ell=0") auto
 have products: "?g*?d<?g*?ell" using bp by (simp only: aa bb)
 have cancelled: "0<?g \<and> ?d<?ell" using products by (simp only: mult_less_cancel1)
 have d: "?d<?ell" by (rule conjunct2[OF cancelled])
 have coprime: "coprime ?ell ?d" by (rule div_gcd_coprime) (use ap in auto)
 have r: "int ?g*int ?ell=rho" using aa a by (metis of_nat_mult)
 have sb: "int ?g*int ?d= -sigma" using bb b by (metis of_nat_mult)
 have s: "int ?g*(-int ?d)=sigma" using sb by (simp add: mult_minus_right)
 have gc: "0<int ?g" using gp by simp
 have faces:
   "biv_support(leading_form rho sigma T)=biv_support(leading_form (int ?ell) (-int ?d) T)"
   for T::"complex poly_operator"
   using global_leading_support_positive_scale[OF gc, where rho="int ?ell" and sigma="-int ?d" and T=T]
   by (simp only: r s)
 show ?thesis using ell d coprime faces[of P] faces[of Q] by blast
qed

lemma crossing_pair_bracket_one_impossible:
 fixes P Q::"complex poly_operator" and rho sigma::int
 assumes rho: "0<rho" and sigma: "sigma\<le>0" and sum: "0<rho+sigma"
 and gen: "(0,1)\<in>biv_support(leading_form rho sigma P)"
 and scalar: "biv_coeff(leading_form rho sigma P) 0 0=0"
 and nonmonomial: "1<card(biv_support(leading_form rho sigma P))"
 and bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 shows False
proof -
 obtain ell d where ell: "0<ell" and d: "d<ell" and coprime: "coprime ell d"
 and Ps: "biv_support(leading_form rho sigma P)=biv_support(leading_form (int ell) (-int d) P)"
 and Qs: "biv_support(leading_form rho sigma Q)=biv_support(leading_form (int ell) (-int d) Q)"
   using crossing_pair_coprime_nat_normal[where P=P and Q=Q, OF rho sigma sum] by auto
 have Pf: "leading_form rho sigma P=leading_form (int ell) (-int d) P"
   by (rule leading_form_eq_of_support_eq[OF Ps])
 have Qf: "leading_form rho sigma Q=leading_form (int ell) (-int d) Q"
   by (rule leading_form_eq_of_support_eq[OF Qs])
 let ?R="leading_form (int ell) (-int d) P"
 let ?F="-leading_form (int ell) (-int d) Q"
 have reverse: "biv_poisson ?R ?F=1" using bracket by (simp only: poisson_first_neg_second Pf Qf)
 have y: "(0,1)\<in>biv_support ?R" using gen by (simp only: Pf)
 have Pdeg: "v_degree (int ell) (-int d) P= -int d"
   by (rule leading_form_degree_of_y_term[OF y])
 have R_hom: "pair_weight (int ell) (-int d) u= -int d" if "u\<in>biv_support ?R" for u
   using that by (simp add: leading_form_def weighted_component_support Pdeg)
 have x: "(1,0)\<in>biv_support ?F"
   by (rule poisson_eq_one_forces_mate_position_term[OF ell _ reverse]) (use R_hom in blast)
 have xQ: "(1,0)\<in>biv_support(leading_form (int ell) (-int d) Q)"
   using x by (simp add: biv_support_def biv_coeff_def)
 have Qdeg: "v_degree (int ell) (-int d) Q=int ell"
   by (rule leading_form_degree_of_x_term[OF xQ])
 have F_hom: "pair_weight (int ell) (-int d) u=int ell" if "u\<in>biv_support ?F" for u
 proof -
   have raw: "u\<in>biv_support(leading_form (int ell) (-int d) Q)"
     using that by (simp add: biv_support_def biv_coeff_def)
   show ?thesis using raw by (simp add: leading_form_def weighted_component_support Qdeg)
 qed
 have card: "1<card(biv_support ?R)" using nonmonomial by (simp only: Pf)
 have scalarR: "biv_coeff ?R 0 0=0" using scalar by (simp only: Pf)
 show False
 proof (cases "d=0")
   case True
   have exclusion: "biv_poisson ?R ?F\<noteq>1"
     by (rule horizontal_nonmonomial_face_excludes_bracket_one[OF ell])
       (use coprime R_hom F_hom scalarR card True in auto)
   show False using reverse exclusion by contradiction
 next
   case False
   have dp: "0<d" using False by simp
   have exclusion: "biv_poisson ?R ?F\<noteq>1"
     by (rule strict_crossing_nonmonomial_face_excludes_bracket_one[OF dp d coprime R_hom F_hom card])
   show False using reverse exclusion by contradiction
 qed
qed

section \<open>One Sided Diagonal Exclusion\<close>

lemma oneSidedSymbol_maximal_diagonal_singleton_face_of_bound:
 fixes T::"complex poly_operator" and N::nat
 assumes side: "\<forall>e\<in>biv_support(pbw_symbol T). pair_grade e\<le>0"
 and d: "d\<in>biv_support(pbw_symbol T)" and diagonal: "fst d=snd d"
 and maximal: "\<forall>e\<in>biv_support(pbw_symbol T). fst e=snd e \<longrightarrow> snd e\<le>snd d"
 and bound: "\<forall>e\<in>biv_support(pbw_symbol T). snd e<N"
 shows "biv_support(leading_form (int N) (1-int N) T)={d}"
proof -
 have coords: "\<forall>e\<in>biv_support(pbw_symbol T). fst e\<le>snd e"
   using side by (auto simp: pair_grade_def)
 have exposed: "\<forall>e\<in>biv_support(pbw_symbol T). e\<noteq>d \<longrightarrow>
   pair_weight (int N) (1-int N) e<pair_weight (int N) (1-int N) d"
   using one_sided_maximal_diagonal_exposed_of_bound[OF coords d diagonal maximal bound]
   by (simp only: diagonal_vertex_weight_pair_weight)
 have top: "pair_weight (int N) (1-int N) e\<le>pair_weight (int N) (1-int N) d"
   if "e\<in>biv_support(pbw_symbol T)" for e
   using exposed that by (cases "e=d") auto
 have member: "d\<in>biv_support(leading_form (int N) (1-int N) T)"
   by (rule symbol_maximizer_mem_leading_form[OF d top])
 have degree: "v_degree (int N) (1-int N) T=pair_weight (int N) (1-int N) d"
   using member by (simp add: leading_form_def weighted_component_support)
 have unique: "e=d" if e: "e\<in>biv_support(leading_form (int N) (1-int N) T)" for e
 proof -
   have full: "e\<in>biv_support(pbw_symbol T)"
     and weight: "pair_weight (int N) (1-int N) e=pair_weight (int N) (1-int N) d"
     using e by (simp_all add: leading_form_def weighted_component_support degree)
   show ?thesis using exposed full weight by (cases "e=d") auto
 qed
 show ?thesis using member unique by blast
qed

lemma oneSidedSymbol_maximal_diagonal_singleton_face:
 fixes T::"complex poly_operator"
 assumes side: "\<forall>e\<in>biv_support(pbw_symbol T). pair_grade e\<le>0"
 and d: "d\<in>biv_support(pbw_symbol T)" and diagonal: "fst d=snd d"
 and maximal: "\<forall>e\<in>biv_support(pbw_symbol T). fst e=snd e \<longrightarrow> snd e\<le>snd d"
 shows "\<exists>N::nat. 0<N \<and> biv_support(leading_form (int N) (1-int N) T)={d}"
proof -
 let ?N="Suc(Max(snd ` biv_support(pbw_symbol T)))"
 have bound: "\<forall>e\<in>biv_support(pbw_symbol T). snd e<?N"
 proof (intro ballI)
   fix e
   assume member: "e\<in>biv_support(pbw_symbol T)"
   have finite: "finite(snd ` biv_support(pbw_symbol T))" by simp
   have image: "snd e\<in>snd ` biv_support(pbw_symbol T)" using member by (rule imageI)
   have "snd e\<le>Max(snd ` biv_support(pbw_symbol T))" by (rule Max_ge[OF finite image])
   then show "snd e<?N" by simp
 qed
 have face: "biv_support(leading_form (int ?N) (1-int ?N) T)={d}"
   by (rule oneSidedSymbol_maximal_diagonal_singleton_face_of_bound[OF side d diagonal maximal bound])
 show ?thesis using face by blast
qed

lemma positive_grade_in_diagonal_leading_face:
 fixes T::"complex poly_operator" and N::nat
 assumes bound: "\<forall>e\<in>biv_support(pbw_symbol T). snd e<N"
 and positive: "\<exists>e\<in>biv_support(pbw_symbol T). 0<pair_grade e"
 shows "\<exists>d\<in>biv_support(leading_form (int N) (1-int N) T). 0<pair_grade d"
proof -
 have coords: "\<exists>e\<in>biv_support(pbw_symbol T). snd e<fst e"
   using positive by (auto simp: pair_grade_def)
 obtain d where d: "d\<in>biv_support(pbw_symbol T)" and grade: "snd d<fst d"
   and top: "\<forall>e\<in>biv_support(pbw_symbol T). diagonal_vertex_weight N e\<le>diagonal_vertex_weight N d"
   using positive_grade_at_diagonal_normal_max[OF finite_biv_support bound coords] by blast
 have weight: "pair_weight (int N) (1-int N) e\<le>pair_weight (int N) (1-int N) d"
   if "e\<in>biv_support(pbw_symbol T)" for e
   using top that by (simp only: diagonal_vertex_weight_pair_weight; blast)
 have face: "d\<in>biv_support(leading_form (int N) (1-int N) T)"
   by (rule symbol_maximizer_mem_leading_form[OF d weight])
 show ?thesis using face grade by (auto simp: pair_grade_def)
qed

lemma diagonal_singleton_face_poisson_ne_one:
 fixes R F::"complex bivariate"
 assumes diagonal: "fst d=snd d" and support: "biv_support R={d}"
 shows "biv_poisson R F\<noteq>1 \<and> biv_poisson F R\<noteq>1"
proof -
 have avoid_y: "(0,1)\<notin>biv_support R" and avoid_x: "(1,0)\<notin>biv_support R"
   using diagonal by (auto simp: support)
 have y: "biv_coeff R 0 1=0" and x: "biv_coeff R 1 0=0"
   using avoid_y avoid_x by (simp_all add: biv_support_def)
 have first: "biv_coeff (biv_poisson R F) 0 0=0"
   by (simp only: poisson_coeff_zero y x mult_zero_left diff_self)
 have second: "biv_coeff (biv_poisson F R) 0 0=0"
   by (simp only: poisson_coeff_zero y x mult_zero_right diff_self)
 show ?thesis using first second by (auto simp: biv_coeff_def)
qed

lemma no_exact_pair_with_maximal_diagonal_of_bound:
 fixes P Q::"complex poly_operator" and N::nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e\<le>0"
 and positive: "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
 and d: "d\<in>biv_support(pbw_symbol P)" and diagonal: "fst d=snd d" and dpos: "0<fst d"
 and maximal: "\<forall>e\<in>biv_support(pbw_symbol P). fst e=snd e \<longrightarrow> snd e\<le>snd d"
 and Pbound: "\<forall>e\<in>biv_support(pbw_symbol P). snd e<N"
 and Qbound: "\<forall>e\<in>biv_support(pbw_symbol Q). snd e<N"
 shows False
proof -
 let ?r="int N" let ?s="1-int N"
 let ?R="leading_form ?r ?s P" let ?F="leading_form ?r ?s Q"
 have support: "biv_support ?R={d}"
   by (rule oneSidedSymbol_maximal_diagonal_singleton_face_of_bound[OF side d diagonal maximal Pbound])
 obtain e where e: "e\<in>biv_support ?F" and ep: "0<pair_grade e"
   using positive_grade_in_diagonal_leading_face[OF Qbound positive] by blast
 have sum: "0<?r+?s" by simp
 have alternatives: "biv_poisson ?F ?R=0 \<or> biv_poisson ?F ?R=1"
   by (rule exactPair_leadingPoisson_zero_or_one[OF P Q sum exact])
 have ne_one: "biv_poisson ?F ?R\<noteq>1"
   using diagonal_singleton_face_poisson_ne_one[OF diagonal support] by blast
 have zero: "biv_poisson ?F ?R=0" using alternatives ne_one by blast
 have dnz: "d\<noteq>(0,0)" using dpos by auto
 have enz: "e\<noteq>(0,0)" using ep by (auto simp: pair_grade_def)
 have Rnonconstant: "\<exists>a\<in>biv_support ?R. a\<noteq>(0,0)" using support dnz by blast
 have Fnonconstant: "\<exists>a\<in>biv_support ?F. a\<noteq>(0,0)" using e enz by blast
 have Rnz: "?R\<noteq>0" using support by auto
 have Fnz: "?F\<noteq>0" using e by auto
 have Rside: "\<forall>a\<in>biv_support ?R. pair_grade a\<le>0"
   by (simp add: support pair_grade_def diagonal)
 have Rhom: "pair_weight ?r ?s a=v_degree ?r ?s P" if "a\<in>biv_support ?R" for a
   using that by (simp add: leading_form_def weighted_component_support)
 have Fhom: "pair_weight ?r ?s a=v_degree ?r ?s Q" if "a\<in>biv_support ?F" for a
   using that by (simp add: leading_form_def weighted_component_support)
 have nonzero: "?r\<noteq>0 \<or> ?s\<noteq>0" by auto
 have Fpositive: "\<exists>a\<in>biv_support ?F. 0<pair_grade a" using e ep by blast
 have ne_zero: "biv_poisson ?R ?F\<noteq>0"
   by (rule poisson_ne_zero_of_homogeneous_faces_grade_separated[OF nonzero Rhom Fhom
     Rnonconstant Fnonconstant Rnz Fnz Rside Fpositive])
 have anti: "biv_poisson ?R ?F= -biv_poisson ?F ?R"
   by (simp add: biv_poisson_def algebra_simps)
 show False using ne_zero zero anti by simp
qed

lemma no_exact_pair_with_maximal_diagonal:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e\<le>0"
 and positive: "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
 and d: "d\<in>biv_support(pbw_symbol P)" and diagonal: "fst d=snd d" and dpos: "0<fst d"
 and maximal: "\<forall>e\<in>biv_support(pbw_symbol P). fst e=snd e \<longrightarrow> snd e\<le>snd d"
 shows False
proof -
 let ?S="biv_support(pbw_symbol P)\<union>biv_support(pbw_symbol Q)"
 let ?N="Suc(Max(snd ` ?S))"
 have bound: "snd e<?N" if "e\<in>?S" for e
 proof -
   have finite: "finite(snd ` ?S)" by simp
   have image: "snd e\<in>snd ` ?S" using that by (rule imageI)
   have "snd e\<le>Max(snd ` ?S)" by (rule Max_ge[OF finite image])
   then show ?thesis by simp
 qed
 have Pb: "\<forall>e\<in>biv_support(pbw_symbol P). snd e<?N" using bound by blast
 have Qb: "\<forall>e\<in>biv_support(pbw_symbol Q). snd e<?N" using bound by blast
 show False
   by (rule no_exact_pair_with_maximal_diagonal_of_bound[OF P Q exact side positive d diagonal dpos maximal Pb Qb])
qed

lemma oneSided_exact_pair_no_positive_diagonal:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e\<le>0"
 and positive: "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
 shows "\<not>(\<exists>d\<in>biv_support(pbw_symbol P). fst d=snd d \<and> 0<fst d)"
proof
 assume exists: "\<exists>d\<in>biv_support(pbw_symbol P). fst d=snd d \<and> 0<fst d"
 let ?S="{d\<in>biv_support(pbw_symbol P). fst d=snd d \<and> 0<fst d}"
 have finite: "finite ?S" by simp
 have nonempty: "?S\<noteq>{}" using exists by blast
 have max_member: "Max(snd ` ?S)\<in>snd ` ?S" by (rule Max_in) (use finite nonempty in auto)
 obtain d where d: "d\<in>?S" and ds: "snd d=Max(snd ` ?S)" using max_member by auto
 have maximal: "snd e\<le>snd d" if e: "e\<in>biv_support(pbw_symbol P)" and eq: "fst e=snd e" for e
 proof (cases "0<fst e")
   case True
   have member: "e\<in>?S" using e eq True by simp
   show ?thesis unfolding ds by (rule Max_ge) (use finite member in auto)
 next
   case False
   then show ?thesis using eq by arith
 qed
 show False by (rule no_exact_pair_with_maximal_diagonal[OF P Q exact side positive _ _ _])
   (use d maximal in auto)
qed

lemma oneSided_exact_pair_strict_grade:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e\<le>0"
 and scalar: "(0,0)\<notin>biv_support(pbw_symbol P)"
 and positive: "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
 shows "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e<0"
proof (intro ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol P)"
 have le: "pair_grade e\<le>0" using side e by blast
 show "pair_grade e<0"
 proof (rule ccontr)
   assume "\<not>pair_grade e<0"
   then have eq: "fst e=snd e" using le by (simp add: pair_grade_def; arith)
   have nonzero: "fst e\<noteq>0"
   proof
     assume zero: "fst e=0"
     have "e=(0,0)" using zero eq by (cases e) auto
     then show False using scalar e by simp
   qed
   have pos: "0<fst e" using nonzero by simp
   have forbidden: "\<not>(\<exists>d\<in>biv_support(pbw_symbol P). fst d=snd d \<and> 0<fst d)"
     by (rule oneSided_exact_pair_no_positive_diagonal[OF P Q exact side positive])
   show False using forbidden e eq pos by blast
 qed
qed

section \<open>HanTan Top Grade\<close>

lemma hantan_weyl_neg:
  "T\<in>(weyl_algebra::complex poly_operator set) \<Longrightarrow> -T\<in>weyl_algebra"
  using opposite_weyl_diff[of 0 T] by (simp add: weyl_algebra_def)
lemma hantan_symbol_neg:
  "T\<in>(weyl_algebra::complex poly_operator set) \<Longrightarrow> pbw_symbol (-T)=-pbw_symbol T"
  using weyl_symbol_sub[of 0 T] by (simp add: weyl_algebra_def)
lemma hantan_support_neg:
  "T\<in>(weyl_algebra::complex poly_operator set) \<Longrightarrow> biv_support (pbw_symbol (-T))=biv_support (pbw_symbol T)"
  by (simp add: hantan_symbol_neg biv_support_def biv_coeff_def)
lemma hantan_pbw_coeff_neg:
  "pbw_coeff (-T) i j=-pbw_coeff T i j" for T :: "complex poly_operator"
  using pbw_coeff_diff[of 0 T i j] by (simp add: pbw_coeff_def coeff_poly_def)
lemma hantan_linear_neg_image:
  "poly_linear T \<Longrightarrow> T (-p)=-T p" for T :: "complex poly_operator"
proof -
  assume linear: "poly_linear T"
  have "T (smult (-1) p)=smult (-1) (T p)" using linear unfolding poly_linear_def by blast
  then show ?thesis by simp
qed
lemma hantan_reverse_sign_exact:
  "op_comp P Q-op_comp Q P=id \<Longrightarrow> poly_linear Q \<Longrightarrow>
    op_comp Q (-P)-op_comp (-P) Q=id"
  for P Q :: "complex poly_operator"
  by (intro impI ext) (simp add: op_comp_def hantan_linear_neg_image fun_eq_iff)

lemma exact_pair_excludes_top_grade_minusOne_positive:
  fixes P Q Ptop Qtop :: "complex poly_operator" and j :: nat
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and Ptop: "Ptop\<in>weyl_algebra" and Qtop: "Qtop\<in>weyl_algebra"
    and j: "1<j" and exact: "op_comp Q P-op_comp P Q=id"
    and Pupper: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u\<le>-1"
    and Qupper: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u\<le>int j"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol Ptop) \<Longrightarrow> pair_grade u=-1"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Qtop) \<Longrightarrow> pair_grade u=int j"
    and Pnz: "Ptop\<noteq>0" and Qnz: "Qtop\<noteq>0"
    and Pcoeff: "\<And>a b. pbw_coeff Ptop a b=(if int a-int b=-1 then pbw_coeff P a b else 0)"
    and Qcoeff: "\<And>a b. pbw_coeff Qtop a b=(if int a-int b=int j then pbw_coeff Q a b else 0)"
  shows False
proof -
  let ?C = "op_comp Qtop Ptop-op_comp Ptop Qtop"
  have positive: "0<j" using j by arith
  have nonzero: "?C\<noteq>0"
    by (rule pureGrade_minusOne_positive_commutator_ne_zero[OF Ptop Qtop positive Pnz Qnz Pgrade Qgrade])
  have QP: "op_comp Qtop Ptop\<in>weyl_algebra" by (rule opposite_weyl_comp[OF Qtop Ptop])
  have PQ: "op_comp Ptop Qtop\<in>weyl_algebra" by (rule opposite_weyl_comp[OF Ptop Qtop])
  have C: "?C\<in>weyl_algebra" by (rule opposite_weyl_diff[OF QP PQ])
  have qpg: "pair_grade u=-1+int j" if "u\<in>biv_support (pbw_symbol (op_comp Qtop Ptop))" for u
    using symbol_mul_grade_eq[OF Qtop Ptop Qgrade Pgrade that] by arith
  have pqg: "pair_grade u=-1+int j" if "u\<in>biv_support (pbw_symbol (op_comp Ptop Qtop))" for u
    using symbol_mul_grade_eq[OF Ptop Qtop Pgrade Qgrade that] by simp
  have grade: "pair_grade u=-1+int j" if "u\<in>biv_support (pbw_symbol ?C)" for u
    by (rule symbol_sub_grade_eq[OF QP PQ qpg pqg that])
  have symbol_nonzero: "pbw_symbol ?C\<noteq>0"
  proof
    assume zero: "pbw_symbol ?C=0"
    have "?C=0" by (rule weyl_symbol_injective[OF C _])
      (use zero in \<open>simp_all add: weyl_algebra_def\<close>)
    then show False using nonzero by contradiction
  qed
  obtain u where u: "u\<in>biv_support (pbw_symbol ?C)"
    using symbol_nonzero by (meson biv_support_empty_iff equals0I)
  have cnz: "pbw_coeff ?C (fst u) (snd u)\<noteq>0"
    using u by (simp add: weyl_symbol_support[OF C] pbw_pair_support_def)
  have ij: "int(fst u)-int(snd u)=-1+int j"
    using grade[OF u] by (simp add: pair_grade_def)
  have comparison: "pbw_coeff (op_comp Q P-op_comp P Q) (fst u) (snd u)=
    pbw_coeff ?C (fst u) (snd u)"
    by (rule top_grade_commutator_coeff_eq[OF P Q Ptop Qtop
      Pupper Qupper Pgrade Qgrade Pcoeff Qcoeff ij])
  have not_origin: "\<not>(fst u=0 \<and> snd u=0)" using ij j by (auto; arith)
  have zero_id: "pbw_coeff (id::complex poly_operator) (fst u) (snd u)=0"
    by (simp add: identity_pbw_coeff not_origin)
  show False using comparison exact zero_id cnz by simp
qed

lemma hantan_adjacent_grade_nonmonomial_impossible:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u=-1"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u=1"
    and exact: "op_comp P Q-op_comp Q P=id"
    and nonmonomial: "1<card(biv_support (pbw_symbol P))"
  shows False
proof -
  have NQ: "-Q\<in>weyl_algebra" by (rule hantan_weyl_neg[OF Q])
  have NQgrade: "pair_grade u=int 1" if "u\<in>biv_support (pbw_symbol (-Q))" for u
    using Qgrade that hantan_support_neg[OF Q] by simp
  have reverse: "op_comp (-Q) P-op_comp P (-Q)=id"
  proof -
    have "op_comp (-Q) P-op_comp P (-Q)=op_comp P Q-op_comp Q P"
      by (rule ext) (simp add: op_comp_def hantan_linear_neg_image[OF weyl_linear[OF P]])
    then show ?thesis using exact by simp
  qed
  have one_positive: "0<(1::nat)" by simp
  have Pgrade1: "pair_grade u=-int 1" if "u\<in>biv_support (pbw_symbol P)" for u
    using Pgrade[OF that] by simp
  obtain f g where Pf: "P=op_comp (op_poly_eval euler_yx f) (y_op ^^ 1)"
    and fdeg: "degree f=0"
    using opposite_grade_exact_pair_forces_generator_forms[where k=1,
      OF P NQ one_positive Pgrade1 NQgrade reverse] by auto
  have constant_poly: "f=[:coeff f 0:]" using fdeg by (metis degree_eq_zeroE coeff_pCons_0)
  have eval_f: "op_poly_eval euler_yx f=op_scalar (coeff f 0)"
    using arg_cong[OF constant_poly, of "op_poly_eval euler_yx"]
    by (simp only: op_poly_eval_const[OF euler_yx_linear])
  have scalar: "P=(\<lambda>p. smult (coeff f 0) (y_op p))"
    using Pf by (simp add: eval_f op_comp_def op_scalar_def)
  have y_symbol: "pbw_symbol (y_op::complex poly_operator)=biv_monom 1 0 1"
    using pbw_symbol_normal_monomial[of 0 1, where 'a=complex]
    by (simp add: normal_monomial_def op_comp_def)
  have symbol: "pbw_symbol P=biv_monom (coeff f 0) 0 1"
    using weyl_symbol_smult[OF weyl_y, of "coeff f 0"]
    by (simp add: scalar y_symbol endpoint_biv_smult_monom)
  have card: "card(biv_support (pbw_symbol P))\<le>1"
    by (cases "coeff f 0=0") (simp_all add: symbol weighted_support_monom)
  show False using nonmonomial card by arith
qed

lemma top_grade_source_case_nonmonomial_impossible:
  fixes P Q Ptop Qtop :: "complex poly_operator" and j :: nat
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and Ptop: "Ptop\<in>weyl_algebra" and Qtop: "Qtop\<in>weyl_algebra"
    and j: "0<j" and exact: "op_comp P Q-op_comp Q P=id"
    and Pupper: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u\<le>-1"
    and Qupper: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u\<le>int j"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol Ptop) \<Longrightarrow> pair_grade u=-1"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Qtop) \<Longrightarrow> pair_grade u=int j"
    and Pnz: "Ptop\<noteq>0" and Qnz: "Qtop\<noteq>0"
    and Pcoeff: "\<And>a b. pbw_coeff Ptop a b=(if int a-int b=-1 then pbw_coeff P a b else 0)"
    and Qcoeff: "\<And>a b. pbw_coeff Qtop a b=(if int a-int b=int j then pbw_coeff Q a b else 0)"
    and nonmonomial: "1<card(biv_support (pbw_symbol Ptop))"
  shows False
proof (cases "j=1")
  case True
  have Qupper1: "pair_grade u\<le>1" if "u\<in>biv_support (pbw_symbol Q)" for u
    using Qupper[OF that] True by simp
  have Qgrade1: "pair_grade u=1" if "u\<in>biv_support (pbw_symbol Qtop)" for u
    using Qgrade[OF that] True by simp
  have Qcoeff1: "pbw_coeff Qtop a b=(if int a-int b=1 then pbw_coeff Q a b else 0)" for a b
    using Qcoeff[of a b] True by simp
  have adjacent: "op_comp Ptop Qtop-op_comp Qtop Ptop=id"
    by (rule adjacent_top_grade_commutator_eq_one[OF P Q Ptop Qtop exact
      Pupper Qupper1 Pgrade Qgrade1 Pcoeff Qcoeff1])
  show False
    by (rule hantan_adjacent_grade_nonmonomial_impossible[OF Ptop Qtop Pgrade Qgrade1 adjacent nonmonomial])
next
  case False
  have greater: "1<j" using j False by arith
  have NP: "-P\<in>weyl_algebra" by (rule hantan_weyl_neg[OF P])
  have NPtop: "-Ptop\<in>weyl_algebra" by (rule hantan_weyl_neg[OF Ptop])
  have NPupper: "pair_grade u\<le>-1" if "u\<in>biv_support (pbw_symbol (-P))" for u
    using Pupper that hantan_support_neg[OF P] by simp
  have NPgrade: "pair_grade u=-1" if "u\<in>biv_support (pbw_symbol (-Ptop))" for u
    using Pgrade that hantan_support_neg[OF Ptop] by simp
  have NPnz: "-Ptop\<noteq>0" using Pnz by simp
  have NPcoeff: "pbw_coeff (-Ptop) a b=(if int a-int b=-1 then pbw_coeff (-P) a b else 0)" for a b
    using Pcoeff[of a b] by (simp add: hantan_pbw_coeff_neg)
  have reverse: "op_comp Q (-P)-op_comp (-P) Q=id"
    by (rule hantan_reverse_sign_exact[OF exact weyl_linear[OF Q]])
  show False by (rule exact_pair_excludes_top_grade_minusOne_positive[OF NP Q NPtop Qtop
    greater reverse NPupper Qupper NPgrade Qgrade NPnz Qnz NPcoeff Qcoeff])
qed

section \<open>HanTan Face Exclusion\<close>

lemma weighted_top_grade_nonmonomial_pair_impossible:
  fixes P Q :: "complex poly_operator" and j :: nat
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and j: "0<j" and exact: "op_comp P Q-op_comp Q P=id"
    and Pupper: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u\<le>-1"
    and Qupper: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u\<le>int j"
    and face: "1<card(biv_support (weighted_component 1 (-1) (-1) (pbw_symbol P)))"
    and Qinhabited: "\<exists>u\<in>biv_support (pbw_symbol Q). pair_grade u=int j"
  shows False
proof -
  obtain Ptop where Ptop: "Ptop\<in>weyl_algebra"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol Ptop) \<Longrightarrow> pair_grade u=-1"
    and Psymbol: "pbw_symbol Ptop=weighted_component 1 (-1) (-1) (pbw_symbol P)"
    using symbol_exact_grade_projection[OF P, where g="-1"] by blast
  obtain Qtop where Qtop: "Qtop\<in>weyl_algebra" and Qnz: "Qtop\<noteq>0"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Qtop) \<Longrightarrow> pair_grade u=int j"
    and Qcoeff: "\<And>a b. pbw_coeff Qtop a b=(if int a-int b=int j then pbw_coeff Q a b else 0)"
    using exists_nonzero_exact_grade_projection[OF Q Qinhabited] by blast
  have Pcoeff: "pbw_coeff Ptop a b=(if int a-int b=-1 then pbw_coeff P a b else 0)" for a b
    using arg_cong[OF Psymbol, of "\<lambda>F. biv_coeff F a b"]
    by (simp add: weyl_symbol_coeff[OF Ptop] weyl_symbol_coeff[OF P]
      weighted_component_coeff pair_weight_def)
  have nonmonomial: "1<card(biv_support (pbw_symbol Ptop))" using face Psymbol by simp
  have Pnz: "Ptop\<noteq>0" using nonmonomial by auto
  show False by (rule top_grade_source_case_nonmonomial_impossible[OF P Q Ptop Qtop
    j exact Pupper Qupper Pgrade Qgrade Pnz Qnz Pcoeff Qcoeff nonmonomial])
qed

lemma hanTan_case_a2_face_impossible:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp P Q-op_comp Q P=id"
    and gen: "(0,1)\<in>biv_support (leading_form 1 (-1) P)"
    and nonmonomial: "1<card(biv_support (leading_form 1 (-1) P))"
  shows False
proof -
  have Pmax: "v_degree 1 (-1) P=-1"
    using gen by (simp add: leading_form_def weighted_component_support pair_weight_def)
  have Pupper: "pair_grade u\<le>-1" if "u\<in>biv_support (pbw_symbol P)" for u
    using symbol_weight_le_v_degree[OF that, where rho=1 and sigma="-1"]
    by (simp add: pair_grade_def pair_weight_def Pmax)
  have Qpositive: "\<exists>u\<in>biv_support (pbw_symbol Q). 0<pair_grade u"
  proof (rule ccontr)
    assume none: "\<not>(\<exists>u\<in>biv_support (pbw_symbol Q). 0<pair_grade u)"
    have Qnonpos: "\<forall>u\<in>biv_support (pbw_symbol Q). pair_grade u\<le>0" using none by auto
    have Pnonpos: "\<forall>u\<in>biv_support (pbw_symbol P). pair_grade u\<le>0"
      by (intro ballI; rule order_trans[OF Pupper]; simp)
    show False using no_exact_pair_both_nonpositive[OF Q P Qnonpos Pnonpos] exact by contradiction
  qed
  let ?M = "Max(pair_grade ` biv_support (pbw_symbol Q))"
  have Qsupport_nonempty: "biv_support (pbw_symbol Q)\<noteq>{}" using Qpositive by blast
  have maximum_member: "?M\<in>pair_grade ` biv_support (pbw_symbol Q)"
    by (rule Max_in) (use Qsupport_nonempty in auto)
  obtain dmax where dmax: "dmax\<in>biv_support (pbw_symbol Q)"
    and max_value: "?M=pair_grade dmax" using maximum_member by auto
  have max_bound: "pair_grade u\<le>?M" if "u\<in>biv_support (pbw_symbol Q)" for u
    by (rule Max_ge) (use that in auto)
  obtain positive_u where pu: "positive_u\<in>biv_support (pbw_symbol Q)"
    and pg: "0<pair_grade positive_u" using Qpositive by blast
  have max_positive: "0<?M" using max_bound[OF pu] pg by arith
  let ?j = "nat ?M"
  have cast: "int ?j=?M" using max_positive by simp
  have j_positive: "0<?j" using max_positive by simp
  have Qupper: "pair_grade u\<le>int ?j" if "u\<in>biv_support (pbw_symbol Q)" for u
    using max_bound[OF that] cast by simp
  have inhabited: "\<exists>u\<in>biv_support (pbw_symbol Q). pair_grade u=int ?j"
    by (rule bexI[of _ dmax]) (use dmax max_value cast in auto)
  have face: "1<card(biv_support (weighted_component 1 (-1) (-1) (pbw_symbol P)))"
    using nonmonomial by (simp add: leading_form_def Pmax)
  show False by (rule weighted_top_grade_nonmonomial_pair_impossible[OF P Q
    j_positive exact Pupper Qupper face inhabited])
qed

end
