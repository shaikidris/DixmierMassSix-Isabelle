theory One_Sided_Global_Affine
  imports Exact_Grade_Commutators One_Sided_Face_Adapters One_Sided_Roof_HanTan
    Fourier_Weyl_Automorphism Weyl_Symbol_Contractions
begin

hide_const (open) Fourier_Weyl_Automorphism.Q

text \<open>Global one-sided dispatch and generation, positive-weight counterexamples, and
affine pair/bracket exclusions.\<close>

section \<open>Affine Pair Generation\<close>

text \<open>Unit-determinant affine generation for degree-one Weyl pairs.\<close>

lemma affine_pair_generates_of_unit_determinant:
 fixes P Q :: "complex poly_operator" and a b c d e f :: complex
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and P_form: "P= op_scalar c+(\<lambda>p. smult a (x_op p))+(\<lambda>p. smult b (y_op p))"
   and Q_form: "Q= op_scalar f+(\<lambda>p. smult d (x_op p))+(\<lambda>p. smult e (y_op p))"
   and determinant: "e*a-d*b=1"
 shows "op_adjoin {P,Q}=weyl_algebra"
proof -
 let ?S = "op_adjoin {P,Q}"
 have P_mem: "P\<in>?S" and Q_mem: "Q\<in>?S"
   by (auto intro: op_adjoin.generator)
 have x_expression: "x_op=(\<lambda>p. smult e (P p))-(\<lambda>p. smult b (Q p))-op_scalar (e*c-b*f)"
 proof (rule ext)
   fix p
   have expand: "smult e (P p)-smult b (Q p)-smult (e*c-b*f) p =
     smult (e*a-d*b) (x_op p)"
     by (simp add: P_form Q_form op_scalar_def smult_add_right smult_diff_right
       smult_smult smult_diff_left smult_add_left algebra_simps)
   show "x_op p=((\<lambda>p. smult e (P p))-(\<lambda>p. smult b (Q p))-op_scalar (e*c-b*f)) p"
     using expand by (simp add: op_scalar_def determinant)
 qed
 have y_expression: "y_op=(\<lambda>p. smult a (Q p))-(\<lambda>p. smult d (P p))-op_scalar (a*f-d*c)"
 proof (rule ext)
   fix p
   have expand: "smult a (Q p)-smult d (P p)-smult (a*f-d*c) p =
     smult (e*a-d*b) (y_op p)"
     by (simp add: P_form Q_form op_scalar_def smult_add_right smult_diff_right
       smult_smult smult_diff_left smult_add_left algebra_simps)
   show "y_op p=((\<lambda>p. smult a (Q p))-(\<lambda>p. smult d (P p))-op_scalar (a*f-d*c)) p"
     using expand by (simp add: op_scalar_def determinant)
 qed
 have x_mem: "x_op\<in>?S"
   using op_adjoin.diff[OF op_adjoin.diff[OF op_adjoin_smult[OF P_mem, of e]
      op_adjoin_smult[OF Q_mem, of b]] op_adjoin.scalar[of "e*c-b*f" "{P,Q}"]]
   by (simp only: x_expression)
 have y_mem: "y_op\<in>?S"
   using op_adjoin.diff[OF op_adjoin.diff[OF op_adjoin_smult[OF Q_mem, of a]
      op_adjoin_smult[OF P_mem, of d]] op_adjoin.scalar[of "a*f-d*c" "{P,Q}"]]
   by (simp only: y_expression)
 have inside: "?S\<subseteq>weyl_algebra"
   by (rule weyl_nested_adjoin) (use P Q in auto)
 have closed: "op_subalgebra ?S"
   by (rule op_adjoin_subalgebra) (use P Q in \<open>auto intro: weyl_linear\<close>)
 show ?thesis by (rule adjoin_eq_top_of_xy_mem[OF inside closed x_mem y_mem])
qed

section \<open>Affine Degree One\<close>

lemma pbwCoeff_eq_zero_of_totalDeg_one:
 fixes T :: "complex poly_operator"
 assumes carrier: "T\<in>weyl_algebra" and degree: "total_degree T=1"
   and high: "2\<le>i+j"
 shows "pbw_coeff T i j=0"
proof (rule ccontr)
 assume nonzero: "pbw_coeff T i j\<noteq>0"
 have member: "(i,j)\<in>biv_support (pbw_symbol T)"
   using nonzero by (simp add: biv_support_def weyl_symbol_coeff[OF carrier])
 have image_member: "(\<lambda>u. fst u+snd u) (i,j)\<in>
   (\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol T)" by (rule imageI[OF member])
 have index_member: "i+j\<in>insert 0 ((\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol T))"
   using image_member by simp
 have bound: "i+j\<le>total_degree T"
   unfolding total_degree_def by (rule Max_ge) (simp, rule index_member)
 show False using bound high degree by arith
qed

lemma affine_native_in_weyl:
 "op_scalar c+(\<lambda>p. smult a (x_op p))+(\<lambda>p. smult b (y_op p))
   \<in>(weyl_algebra::complex poly_operator set)"
 unfolding weyl_algebra_def
 by (intro op_adjoin.add op_adjoin.scalar op_adjoin_smult)
    (auto intro: op_adjoin.generator)

lemma affine_native_coeff:
 "pbw_coeff (op_scalar c+(\<lambda>p. smult a (x_op p))+(\<lambda>p. smult b (y_op p))) i j =
   (if i=0\<and>j=0 then c else 0)+(if i=1\<and>j=0 then a else 0)+(if i=0\<and>j=1 then b else 0)"
 for a b c :: complex
proof -
 have x: "(x_op::complex poly_operator)=normal_monomial 1 0"
   by (rule ext) (simp add: normal_monomial_apply x_op_def)
 have y: "(y_op::complex poly_operator)=normal_monomial 0 1"
   by (rule ext) (simp add: normal_monomial_apply y_op_def)
 have scalar: "op_scalar c=(\<lambda>p. smult c (normal_monomial 0 0 p))"
   by (simp add: op_scalar_def)
 show ?thesis
   by (simp only: pbw_coeff_add x y scalar pbw_coeff_smult pbw_coeff_normal_monomial;
       simp)
qed

lemma affine_reconstruction_of_totalDeg_one:
 fixes T :: "complex poly_operator"
 assumes carrier: "T\<in>weyl_algebra" and degree: "total_degree T=1"
 shows "T= op_scalar (pbw_coeff T 0 0)+
   (\<lambda>p. smult (pbw_coeff T 1 0) (x_op p))+
   (\<lambda>p. smult (pbw_coeff T 0 1) (y_op p))"
proof (rule weyl_pbw_injective[OF carrier affine_native_in_weyl])
 fix i j
 show "pbw_coeff T i j = pbw_coeff
   (op_scalar (pbw_coeff T 0 0)+(\<lambda>p. smult (pbw_coeff T 1 0) (x_op p))+
   (\<lambda>p. smult (pbw_coeff T 0 1) (y_op p))) i j"
 proof (cases "i+j\<le>1")
   case True
   have cases: "(i=0\<and>j=0)\<or>(i=1\<and>j=0)\<or>(i=0\<and>j=1)" using True by arith
   then show ?thesis by (elim disjE) (simp_all add: affine_native_coeff)
 next
   case False
   have high: "2\<le>i+j" using False by arith
   have zero: "pbw_coeff T i j=0"
     by (rule pbwCoeff_eq_zero_of_totalDeg_one[OF carrier degree high])
   show ?thesis using high by (simp only: affine_native_coeff zero; auto)
 qed
qed

lemma leadingForm_linear_coeff_of_vDeg_one:
 fixes T :: "complex poly_operator"
 assumes carrier: "T\<in>weyl_algebra" and degree: "v_degree 1 1 T=1"
   and index: "i+j=1"
 shows "biv_coeff (leading_form 1 1 T) i j=pbw_coeff T i j"
proof -
 have cast_index: "int(i+j)=1" using arg_cong[OF index, of int] by simp
 have weight: "pair_weight 1 1 (i,j)=1"
   using cast_index by (simp add: pair_weight_def)
 show ?thesis by (simp only: leading_form_def weighted_component_coeff degree weight
   if_True weyl_symbol_coeff[OF carrier]; simp)
qed

lemma affine_determinant_one_of_diagonal_bracket_one:
 fixes P Q :: "complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and P_degree: "v_degree 1 1 P=1" and Q_degree: "v_degree 1 1 Q=1"
   and bracket: "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)=1"
 shows "pbw_coeff Q 0 1*pbw_coeff P 1 0-pbw_coeff Q 1 0*pbw_coeff P 0 1=1"
proof -
 have constant_coefficient:
   "biv_coeff (biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)) 0 0=1"
   using bracket by (simp add: biv_coeff_def)
 have Px: "biv_coeff (leading_form 1 1 P) 1 0=pbw_coeff P 1 0"
   by (rule leadingForm_linear_coeff_of_vDeg_one[OF P P_degree]) simp
 have Py: "biv_coeff (leading_form 1 1 P) 0 1=pbw_coeff P 0 1"
   by (rule leadingForm_linear_coeff_of_vDeg_one[OF P P_degree]) simp
 have Qx: "biv_coeff (leading_form 1 1 Q) 1 0=pbw_coeff Q 1 0"
   by (rule leadingForm_linear_coeff_of_vDeg_one[OF Q Q_degree]) simp
 have Qy: "biv_coeff (leading_form 1 1 Q) 0 1=pbw_coeff Q 0 1"
   by (rule leadingForm_linear_coeff_of_vDeg_one[OF Q Q_degree]) simp
 show ?thesis using constant_coefficient
   by (simp only: poisson_coeff_zero Px Py Qx Qy)
qed

section \<open>One Sided Global Dispatch\<close>

lemma global_exact_mate_positive_grade:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>e\<in>biv_support(pbw_symbol P). pair_grade e\<le>0"
 shows "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
proof (rule ccontr)
 assume "\<not>(\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e)"
 then have Qside: "\<forall>e\<in>biv_support(pbw_symbol Q). pair_grade e\<le>0" by auto
 show False using no_exact_pair_both_nonpositive[OF P Q side Qside] exact by blast
qed

lemma oneSided_exact_pair_has_generator:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and exact: "op_comp Q P- op_comp P Q=id"
 shows "(0,1)\<in>biv_support(pbw_symbol P)"
proof -
 obtain rho sigma where bracket: "biv_poisson(leading_form rho sigma Q)(leading_form rho sigma P)=1"
   using exists_integer_positive_direction_leading_bracket_one[OF P Q pn qn ps qs side exact]
     by blast
 show ?thesis using one_sided_leading_bracket_one_forces_generator[OF P Q side bracket] by blast
qed

lemma oneSided_exact_pair_face_dispatch:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and other: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,1)"
 shows "(\<exists>d\<in>biv_support(leading_form 1 (-1) P). d\<noteq>(0,1) \<and> (0,1)\<in>biv_support(leading_form 1 (-1) P)) \<or>
 (\<exists>rho sigma::int. 0<rho+sigma \<and> (0,1)\<in>biv_support(leading_form rho sigma P) \<and> (\<exists>d\<in>biv_support(leading_form rho sigma P). d\<noteq>(0,1)))"
proof -
 have positive: "\<exists>d\<in>biv_support(pbw_symbol Q). 0<pair_grade d"
   by (rule global_exact_mate_positive_grade[OF P Q exact side])
 have strict: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d<0"
   by (rule oneSided_exact_pair_strict_grade[OF P Q exact side ps positive])
 have gen: "(0,1)\<in>biv_support(pbw_symbol P)"
   by (rule oneSided_exact_pair_has_generator[OF P Q pn qn ps qs side exact])
 show ?thesis by (rule one_sided_symbol_face_dispatch[OF strict gen other])
qed

lemma oneSided_exact_pair_grade_boundary_impossible:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and gen: "(0,1)\<in>biv_support(leading_form 1 (-1) P)"
 and other: "\<exists>d\<in>biv_support(leading_form 1 (-1) P). d\<noteq>(0,1)"
 shows False
proof -
 have NQ: "-Q\<in>weyl_algebra" by (rule hantan_weyl_neg[OF Q])
 have reverse: "op_comp P (-Q)- op_comp (-Q) P=id"
   using exact
     by (intro ext) (simp add: op_comp_def hantan_linear_neg_image[OF weyl_linear[OF P]] fun_eq_iff)
 obtain d where d: "d\<in>biv_support(leading_form 1 (-1) P)" and dn: "d\<noteq>(0,1)" using other by blast
 have subset: "{(0,1),d}\<subseteq>biv_support(leading_form 1 (-1) P)" using gen d by blast
 have card: "1<card(biv_support(leading_form 1 (-1) P))"
   using card_mono[OF finite_biv_support subset] dn by auto
 show False by (rule hanTan_case_a2_face_impossible[OF P NQ reverse gen card])
qed

lemma oneSided_exact_pair_strict_face:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and other: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,1)"
 shows "\<exists>rho sigma::int. 0<rho+sigma \<and> (0,1)\<in>biv_support(leading_form rho sigma P) \<and> (\<exists>d\<in>biv_support(leading_form rho sigma P). d\<noteq>(0,1))"
 using oneSided_exact_pair_face_dispatch[OF P Q exact side pn qn ps qs other]
   oneSided_exact_pair_grade_boundary_impossible[OF P Q exact] by blast

lemma oneSided_exact_pair_strict_negative_face:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and other: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,1)"
 shows "\<exists>rho sigma::int. 0<rho \<and> sigma\<le>0 \<and> 0<rho+sigma \<and> (0,1)\<in>biv_support(leading_form rho sigma P) \<and>
 (\<exists>d\<in>biv_support(leading_form rho sigma P). d\<noteq>(0,1) \<and> fst d+1<snd d)"
proof -
 obtain rho sigma d where sum: "0<rho+sigma" and gen: "(0,1)\<in>biv_support(leading_form rho sigma P)"
   and d: "d\<in>biv_support(leading_form rho sigma P)" and dn: "d\<noteq>(0,1)"
   using oneSided_exact_pair_strict_face[OF P Q exact side pn qn ps qs other] by blast
 have positive: "\<exists>d\<in>biv_support(pbw_symbol Q). 0<pair_grade d"
   by (rule global_exact_mate_positive_grade[OF P Q exact side])
 have strict: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d<0"
   by (rule oneSided_exact_pair_strict_grade[OF P Q exact side ps positive])
 have sign: "0<rho \<and> sigma\<le>0 \<and> fst d+1<snd d"
   by (rule one_sided_symbol_face_normal_sign[OF strict sum gen d dn])
 show ?thesis using sign sum gen d dn by blast
qed

lemma oneSided_exact_pair_selected_face_bracket_zero:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and other: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,1)"
 shows "\<exists>rho sigma::int. 0<rho \<and> sigma\<le>0 \<and> 0<rho+sigma \<and> (0,1)\<in>biv_support(leading_form rho sigma P) \<and>
 1<card(biv_support(leading_form rho sigma P)) \<and> biv_poisson(leading_form rho sigma Q)(leading_form rho sigma P)=0"
proof -
 obtain rho sigma d where rho: "0<rho" and sigma: "sigma\<le>0" and sum: "0<rho+sigma"
 and gen: "(0,1)\<in>biv_support(leading_form rho sigma P)"
 and d: "d\<in>biv_support(leading_form rho sigma P)" and dn: "d\<noteq>(0,1)"
   using oneSided_exact_pair_strict_negative_face[OF P Q exact side pn qn ps qs other] by blast
 have subset: "{(0,1),d}\<subseteq>biv_support(leading_form rho sigma P)" using gen d by blast
 have card: "1<card(biv_support(leading_form rho sigma P))"
   using card_mono[OF finite_biv_support subset] dn by auto
 have absent: "(0,0)\<notin>biv_support(leading_form rho sigma P)"
   using ps leading_support_subset[of rho sigma P] by blast
 have scalar: "biv_coeff(leading_form rho sigma P) 0 0=0"
   using absent by (simp add: biv_support_def)
 have zero: "biv_poisson(leading_form rho sigma Q)(leading_form rho sigma P)=0"
   using exactPair_leadingPoisson_zero_or_one[OF P Q sum exact]
     crossing_pair_bracket_one_impossible[OF rho sigma sum gen scalar card] by blast
 show ?thesis using rho sigma sum gen card zero by blast
qed

lemma collinear_exponents_nonpositive_vs_positive_weight:
 fixes rho sigma::int and a b::"nat\<times>nat"
 assumes an: "a\<noteq>(0,0)"
 and collinear: "snd a*fst b=fst a*snd b"
 and aw: "pair_weight rho sigma a\<le>0" and bw: "0<pair_weight rho sigma b"
 shows False
proof -
 have col: "int(snd a)*int(fst b)=int(fst a)*int(snd b)"
   using arg_cong[OF collinear, of int] by (simp only: of_nat_mult)
 have cross_x: "int(snd b)*int(fst a)=int(snd a)*int(fst b)"
   using col by (simp only: mult.commute)
 have cross_y: "int(fst b)*int(snd a)=int(fst a)*int(snd b)"
   using col by (simp only: mult.commute)
 have identity_x: "pair_weight rho sigma b*int(fst a)=pair_weight rho sigma a*int(fst b)"
 proof -
   have "pair_weight rho sigma b*int(fst a)=
     rho*int(fst b)*int(fst a)+sigma*(int(snd b)*int(fst a))"
     by (simp add: pair_weight_def algebra_simps)
   also have "...=rho*int(fst b)*int(fst a)+sigma*(int(snd a)*int(fst b))"
     by (rule arg_cong[OF cross_x])
   also have "...=pair_weight rho sigma a*int(fst b)"
     by (simp add: pair_weight_def algebra_simps)
   finally show ?thesis .
 qed
 have identity_y: "pair_weight rho sigma b*int(snd a)=pair_weight rho sigma a*int(snd b)"
 proof -
   have "pair_weight rho sigma b*int(snd a)=
     rho*(int(fst b)*int(snd a))+sigma*int(snd b)*int(snd a)"
     by (simp add: pair_weight_def algebra_simps)
   also have "...=rho*(int(fst a)*int(snd b))+sigma*int(snd b)*int(snd a)"
     by (rule arg_cong[OF cross_y])
   also have "...=pair_weight rho sigma a*int(snd b)"
     by (simp add: pair_weight_def algebra_simps)
   finally show ?thesis .
 qed
 have either: "0<fst a \<or> 0<snd a" using an by (cases a) auto
 from either show False
 proof
   assume first: "0<fst a"
   have left: "0<pair_weight rho sigma b*int(fst a)"
     by (rule mult_pos_pos[OF bw]) (use first in simp)
   have right: "pair_weight rho sigma a*int(fst b)\<le>0" by (rule mult_nonpos_nonneg[OF aw]) simp
   show False using identity_x left right by arith
 next
   assume second: "0<snd a"
   have left: "0<pair_weight rho sigma b*int(snd a)"
     by (rule mult_pos_pos[OF bw]) (use second in simp)
   have right: "pair_weight rho sigma a*int(snd b)\<le>0" by (rule mult_nonpos_nonneg[OF aw]) simp
   show False using identity_y left right by arith
 qed
qed

lemma poisson_ne_zero_of_opposite_face_weight_signs:
 fixes rho sigma m n::int and R F::"complex bivariate"
 assumes weight: "rho\<noteq>0 \<or> sigma\<noteq>0"
 and Rhom: "\<And>a. a\<in>biv_support R \<Longrightarrow> pair_weight rho sigma a=m"
 and Fhom: "\<And>b. b\<in>biv_support F \<Longrightarrow> pair_weight rho sigma b=n"
 and scalar: "(0,0)\<notin>biv_support R" and R: "R\<noteq>0" and F: "F\<noteq>0"
 and m: "m\<le>0" and n: "0<n"
 shows "biv_poisson R F\<noteq>0"
proof
 assume zero: "biv_poisson R F=0"
 obtain a b where a: "a\<in>biv_support R" and b: "b\<in>biv_support F"
 and col: "(of_nat(snd a)::complex)* of_nat(fst b)- of_nat(fst a)* of_nat(snd b)=0"
   using poisson_homogeneous_support_endpoints_collinear[OF weight Rhom Fhom R F zero] by blast
 have cast: "(of_nat(snd a*fst b)::complex)= of_nat(fst a*snd b)" using col by simp
 have colnat: "snd a*fst b=fst a*snd b" using cast by (simp only: of_nat_eq_iff)
 have an: "a\<noteq>(0,0)" using scalar a by blast
 have aw: "pair_weight rho sigma a\<le>0" using Rhom[OF a] m by simp
 have bw: "0<pair_weight rho sigma b" using Fhom[OF b] n by simp
 show False by (rule collinear_exponents_nonpositive_vs_positive_weight[OF an colnat aw bw])
qed

lemma crossing_zero_bracket_impossible_of_mate_positive_grade:
 fixes P Q::"complex poly_operator" and rho sigma::int
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and rho: "0<rho" and sigma: "sigma\<le>0" and sum: "0<rho+sigma"
 and gen: "(0,1)\<in>biv_support(leading_form rho sigma P)"
 and scalar: "(0,0)\<notin>biv_support(pbw_symbol P)"
 and positive: "\<exists>a\<in>biv_support(pbw_symbol Q). 0<pair_grade a"
 and zero: "biv_poisson(leading_form rho sigma Q)(leading_form rho sigma P)=0"
 shows False
proof -
 let ?R="leading_form rho sigma P" let ?F="leading_form rho sigma Q"
 have Pdeg: "v_degree rho sigma P=sigma" using gen
   by (simp add: leading_form_def weighted_component_support pair_weight_def)
 have Qdeg: "0<v_degree rho sigma Q"
   by (rule positive_grade_forces_positive_crossing_v_degree[OF rho sum positive])
 have Rhom: "pair_weight rho sigma a=v_degree rho sigma P" if "a\<in>biv_support ?R" for a
   using that by (simp add: leading_form_def weighted_component_support)
 have Fhom: "pair_weight rho sigma a=v_degree rho sigma Q" if "a\<in>biv_support ?F" for a
   using that by (simp add: leading_form_def weighted_component_support)
 have Rs: "(0,0)\<notin>biv_support ?R" using scalar leading_support_subset[of rho sigma P] by blast
 have Rnz: "?R\<noteq>0" using gen by auto
 have Qnz: "pbw_symbol Q\<noteq>0" using positive by auto
 have degree: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value(v_degree rho sigma Q)"
   using Qnz by (cases "weighted_degree rho sigma (pbw_symbol Q)") (simp_all add: v_degree_def)
 have Fnz: "?F\<noteq>0" unfolding leading_form_def by (rule weighted_top_component_nonzero[OF degree])
 have weight: "rho\<noteq>0 \<or> sigma\<noteq>0" using rho by auto
 have Pnonpos: "v_degree rho sigma P\<le>0" using Pdeg sigma by simp
 have ne: "biv_poisson ?R ?F\<noteq>0"
   by (rule poisson_ne_zero_of_opposite_face_weight_signs[OF weight Rhom Fhom Rs Rnz Fnz Pnonpos Qdeg])
 have anti: "biv_poisson ?R ?F= -biv_poisson ?F ?R" by (simp add: biv_poisson_def algebra_simps)
 show False using zero anti ne by simp
qed

lemma oneSided_exact_pair_nonmonomial_impossible:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 and pn: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 and qn: "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 and ps: "(0,0)\<notin>biv_support(pbw_symbol P)" and qs: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 and other: "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,1)"
 shows False
proof -
 obtain rho sigma where rho: "0<rho" and sigma: "sigma\<le>0" and sum: "0<rho+sigma"
 and gen: "(0,1)\<in>biv_support(leading_form rho sigma P)"
 and zero: "biv_poisson(leading_form rho sigma Q)(leading_form rho sigma P)=0"
   using oneSided_exact_pair_selected_face_bracket_zero[OF P Q exact side pn qn ps qs other]
     by blast
 have positive: "\<exists>a\<in>biv_support(pbw_symbol Q). 0<pair_grade a"
   by (rule global_exact_mate_positive_grade[OF P Q exact side])
 show False
   by (rule crossing_zero_bracket_impossible_of_mate_positive_grade[OF P Q rho sigma sum gen ps positive zero])
qed

section \<open>One Sided Global Generation\<close>

lemma global_exact_left_nonzero:
 fixes P Q::"complex poly_operator"
 assumes Q: "Q\<in>weyl_algebra" and exact: "op_comp Q P- op_comp P Q=id"
 shows "P\<noteq>0"
proof
 assume zero: "P=0"
 have "(id::complex poly_operator)=0"
   using exact poly_linear_zero_image[OF weyl_linear[OF Q]]
   by (simp add: zero op_comp_def fun_eq_iff)
 then show False using grade_generation_identity_nonzero by contradiction
qed

lemma global_exact_right_nonzero:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and exact: "op_comp Q P- op_comp P Q=id"
 shows "Q\<noteq>0"
proof
 assume zero: "Q=0"
 have "(id::complex poly_operator)=0"
   using exact poly_linear_zero_image[OF weyl_linear[OF P]]
   by (simp add: zero op_comp_def fun_eq_iff)
 then show False using grade_generation_identity_nonzero by contradiction
qed

lemma global_scalar_free_nonzero_nonconstant:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and nonzero: "P\<noteq>0"
 and scalar: "(0,0)\<notin>biv_support(pbw_symbol P)"
 shows "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
proof (rule ccontr)
 assume no: "\<not>(\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0))"
 have empty: "biv_support(pbw_symbol P)={}"
 proof (rule equals0I)
   fix d
   assume member: "d\<in>biv_support(pbw_symbol P)"
   have equal: "d=(0,0)"
   proof (rule ccontr)
     assume different: "d\<noteq>(0,0)"
     have "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
       by (rule bexI[where x=d]) (rule different, rule member)
     then show False using no by contradiction
   qed
   show False using member scalar equal by simp
 qed
 have symbol: "pbw_symbol P=0" using empty by simp
 have zero_carrier: "(0::complex poly_operator)\<in>weyl_algebra" by (simp add: weyl_algebra_def)
 have symbol_equal: "pbw_symbol P=pbw_symbol (0::complex poly_operator)" using symbol by simp
 have "P=0" by (rule weyl_symbol_injective[OF P zero_carrier symbol_equal])
 then show False using nonzero by contradiction
qed

lemma scalar_free_exact_pair_left_nonconstant:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and scalar: "(0,0)\<notin>biv_support(pbw_symbol P)"
 shows "\<exists>d\<in>biv_support(pbw_symbol P). d\<noteq>(0,0)"
 by (rule global_scalar_free_nonzero_nonconstant[OF P global_exact_left_nonzero[OF Q exact] scalar])

lemma scalar_free_exact_pair_right_nonconstant:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and scalar: "(0,0)\<notin>biv_support(pbw_symbol Q)"
 shows "\<exists>d\<in>biv_support(pbw_symbol Q). d\<noteq>(0,0)"
 by (rule global_scalar_free_nonzero_nonconstant[OF Q global_exact_right_nonzero[OF P exact] scalar])

lemma oneSided_nonpositive_exact_pair_generates:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0"
 shows "op_adjoin {P,Q}=weyl_algebra"
proof -
 let ?P="remove_pbw_constant P" let ?Q="remove_pbw_constant Q"
 have Pc: "?P\<in>weyl_algebra" and Qc: "?Q\<in>weyl_algebra"
   by (rule remove_pbw_constant_carrier[OF P], rule remove_pbw_constant_carrier[OF Q])
 have pair: "op_comp ?Q ?P- op_comp ?P ?Q=id" by (rule remove_pbw_constant_exact_pair[OF P Q exact])
 have Pside: "\<forall>d\<in>biv_support(pbw_symbol ?P). pair_grade d\<le>0"
   by (intro ballI; rule remove_pbw_constant_preserves_nonpositive_grades[OF P]) (use side in auto)
 have Ps: "(0,0)\<notin>biv_support(pbw_symbol ?P)" by (rule remove_pbw_constant_scalar_free[OF P])
 have Qs: "(0,0)\<notin>biv_support(pbw_symbol ?Q)" by (rule remove_pbw_constant_scalar_free[OF Q])
 have Pn: "\<exists>d\<in>biv_support(pbw_symbol ?P). d\<noteq>(0,0)"
   by (rule scalar_free_exact_pair_left_nonconstant[OF Pc Qc pair Ps])
 have Qn: "\<exists>d\<in>biv_support(pbw_symbol ?Q). d\<noteq>(0,0)"
   by (rule scalar_free_exact_pair_right_nonconstant[OF Pc Qc pair Qs])
 have only: "d=(0,1)" if "d\<in>biv_support(pbw_symbol ?P)" for d
 proof (rule ccontr)
   assume "d\<noteq>(0,1)"
   then have other: "\<exists>d\<in>biv_support(pbw_symbol ?P). d\<noteq>(0,1)" using that by blast
   show False
     by (rule oneSided_exact_pair_nonmonomial_impossible[OF Pc Qc pair Pside Pn Qn Ps Qs other])
 qed
 have grade: "pair_grade d= -int 1" if "d\<in>biv_support(pbw_symbol ?P)" for d
   by (simp add: only[OF that] pair_grade_def)
 have positive: "0<(1::nat)" by simp
 have generation: "op_adjoin {?P,?Q}=weyl_algebra"
   by (rule pure_negative_grade_exact_pair_generates[OF Pc Qc positive grade pair])
 show ?thesis by (rule generation_of_remove_pbw_constant_generation[OF P Q generation])
qed

lemma oneSided_nonnegative_exact_pair_generates:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id"
 and side: "\<forall>d\<in>biv_support(pbw_symbol P). 0\<le>pair_grade d"
 shows "op_adjoin {P,Q}=weyl_algebra"
proof -
 have Pc: "fourier_alg_hom P\<in>weyl_algebra" and Qc: "fourier_alg_hom Q\<in>weyl_algebra"
   by (rule fourier_alg_hom_closed[OF P], rule fourier_alg_hom_closed[OF Q])
 have mapped:
   "op_comp(fourier_alg_hom Q)(fourier_alg_hom P)- op_comp(fourier_alg_hom P)(fourier_alg_hom Q)=id"
 proof -
   have "fourier_alg_hom(op_comp Q P- op_comp P Q)=fourier_alg_hom id" using exact by simp
   then show ?thesis
     by (simp only: fourier_alg_hom_diff[OF fourier_weyl_comp[OF Q P] fourier_weyl_comp[OF P Q]]
     fourier_alg_hom_comp[OF Q P] fourier_alg_hom_comp[OF P Q] fourier_alg_hom_id)
 qed
 have Pside: "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). pair_grade d\<le>0"
 proof (intro ballI)
   fix d assume d: "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
   have member: "pair_grade d\<in>uminus ` (pair_grade ` biv_support(pbw_symbol P))"
     using fourier_gradeSupport_subset[OF P] d by blast
   obtain e where e: "e\<in>biv_support(pbw_symbol P)" and eq: "pair_grade d= -pair_grade e"
     using member by auto
   show "pair_grade d\<le>0" using side e by (simp add: eq)
 qed
 have generated: "op_adjoin {fourier_alg_hom P,fourier_alg_hom Q}=weyl_algebra"
   by (rule oneSided_nonpositive_exact_pair_generates[OF Pc Qc mapped Pside])
 show ?thesis using adjoin_fourier_eq_top_iff[OF P Q] generated by blast
qed

lemma hanTanOneSidedGrades_proved:
 "\<forall>P Q::complex poly_operator. P\<in>weyl_algebra \<longrightarrow> Q\<in>weyl_algebra \<longrightarrow>
 op_comp Q P- op_comp P Q=id \<longrightarrow>
 ((\<forall>d\<in>biv_support(pbw_symbol P). 0\<le>pair_grade d) \<or> (\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0)) \<longrightarrow>
 op_adjoin {P,Q}=weyl_algebra"
 using oneSided_nonnegative_exact_pair_generates oneSided_nonpositive_exact_pair_generates by blast

lemma ggv_grades_opposite_proved:
 "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<exists>d\<in>biv_support(pbw_symbol P). 0<pair_grade d) \<and> (\<exists>d\<in>biv_support(pbw_symbol P). pair_grade d<0)"
proof (intro allI impI)
 fix P Q::"complex poly_operator" assume counterexample: "is_counterexample_pair P Q"
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id" and nongeneration: "op_adjoin {P,Q}\<noteq>weyl_algebra"
   using counterexample by (auto simp: is_counterexample_pair_def)
 have pos: "\<exists>d\<in>biv_support(pbw_symbol P). 0<pair_grade d"
 proof (rule ccontr)
   assume "\<not>(\<exists>d\<in>biv_support(pbw_symbol P). 0<pair_grade d)"
   then have side: "\<forall>d\<in>biv_support(pbw_symbol P). pair_grade d\<le>0" by auto
   show False using oneSided_nonpositive_exact_pair_generates[OF P Q exact side] nongeneration
     by contradiction
 qed
 have neg: "\<exists>d\<in>biv_support(pbw_symbol P). pair_grade d<0"
 proof (rule ccontr)
   assume "\<not>(\<exists>d\<in>biv_support(pbw_symbol P). pair_grade d<0)"
   then have side: "\<forall>d\<in>biv_support(pbw_symbol P). 0\<le>pair_grade d" by auto
   show False using oneSided_nonnegative_exact_pair_generates[OF P Q exact side] nongeneration
     by contradiction
 qed
 show "(\<exists>d\<in>biv_support(pbw_symbol P). 0<pair_grade d) \<and> (\<exists>d\<in>biv_support(pbw_symbol P). pair_grade d<0)"
   using pos neg by blast
qed

section \<open>Counterexample Positive Weight\<close>

lemma positive_grade_weight_ge_rho:
 assumes rho: "0<rho" and sum: "0<rho+sigma" and grade: "0<pair_grade a"
 shows "rho\<le>pair_weight rho sigma a"
proof -
 have gap: "1\<le>int(fst a)-int(snd a)" using grade by (simp add: pair_grade_def)
 have first: "rho\<le>rho*(int(fst a)-int(snd a))"
   using mult_left_mono[OF gap, of rho] rho by simp
 have rest: "0\<le>(rho+sigma)*int(snd a)" using sum by simp
 have expand: "pair_weight rho sigma a=rho*(int(fst a)-int(snd a))+(rho+sigma)*int(snd a)"
   by (simp add: pair_weight_def algebra_simps)
 show ?thesis using first rest by (simp only: expand; arith)
qed

lemma negative_grade_weight_ge_sigma:
 assumes sigma: "0<sigma" and sum: "0<rho+sigma" and grade: "pair_grade a<0"
 shows "sigma\<le>pair_weight rho sigma a"
proof -
 have gap: "1\<le>int(snd a)-int(fst a)" using grade by (simp add: pair_grade_def)
 have first: "sigma\<le>sigma*(int(snd a)-int(fst a))"
   using mult_left_mono[OF gap, of sigma] sigma by simp
 have rest: "0\<le>(rho+sigma)*int(fst a)" using sum by simp
 have expand: "pair_weight rho sigma a=sigma*(int(snd a)-int(fst a))+(rho+sigma)*int(fst a)"
   by (simp add: pair_weight_def algebra_simps)
 show ?thesis using first rest by (simp only: expand; arith)
qed

lemma counterexample_vDeg_ge_rho_of_positive_grade:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho" and sum: "0<rho+sigma"
 shows "rho\<le>v_degree rho sigma P"
proof -
 obtain a where a: "a\<in>biv_support(pbw_symbol P)" and grade: "0<pair_grade a"
   using ggv_grades_opposite_proved pair by blast
 have lower: "rho\<le>pair_weight rho sigma a"
   by (rule positive_grade_weight_ge_rho[OF rho sum grade])
 show ?thesis using lower symbol_weight_le_v_degree[OF a, of rho sigma] by arith
qed

lemma counterexample_vDeg_ge_sigma_of_negative_grade:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and sigma: "0<sigma" and sum: "0<rho+sigma"
 shows "sigma\<le>v_degree rho sigma P"
proof -
 obtain a where a: "a\<in>biv_support(pbw_symbol P)" and grade: "pair_grade a<0"
   using ggv_grades_opposite_proved pair by blast
 have lower: "sigma\<le>pair_weight rho sigma a"
   by (rule negative_grade_weight_ge_sigma[OF sigma sum grade])
 show ?thesis using lower symbol_weight_le_v_degree[OF a, of rho sigma] by arith
qed

lemma counterexample_vDeg_pos_all_directions:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "0<v_degree rho sigma P"
proof (cases "0<rho")
 case True
 have "rho\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_rho_of_positive_grade[OF pair True])
      (use direction in \<open>simp add: is_direction_def\<close>)
 then show ?thesis using True by arith
next
 case False
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have sigma: "0<sigma" using sum False by arith
 have "sigma\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_sigma_of_negative_grade[OF pair sigma sum])
 then show ?thesis using sigma by arith
qed

section \<open>Affine Bracket Exclusion\<close>

lemma affine_linear_neg_image:
 "poly_linear T \<Longrightarrow> T (-p)=-T p" for T :: "complex poly_operator"
proof -
 assume linear: "poly_linear T"
 have "T (smult (-1) p)=smult (-1) (T p)" using linear unfolding poly_linear_def by blast
 then show ?thesis by simp
qed

lemma isCounterexamplePair_swap_neg:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "is_counterexample_pair Q (-P)"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and exact: "op_comp Q P-op_comp P Q=id"
   and nongeneration: "op_adjoin {P,Q}\<noteq>weyl_algebra"
   using pair by (auto simp: is_counterexample_pair_def)
 have zero: "(0::complex poly_operator)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_zero)
 have negP: "-P\<in>weyl_algebra"
   using P zero weyl_subalgebra by (auto simp: op_subalgebra_def)
 have swapped_exact: "op_comp (-P) Q-op_comp Q (-P)=id"
 proof (rule ext)
   fix p
   have original: "Q(P p)-P(Q p)=p"
     using fun_cong[OF exact, of p] by (simp add: op_comp_def)
   show "(op_comp (-P) Q-op_comp Q (-P)) p=id p"
     using original by (simp add: op_comp_def
       affine_linear_neg_image[OF weyl_linear[OF Q]] algebra_simps)
 qed
 have closed_original: "op_subalgebra (op_adjoin {P,Q})"
   by (rule op_adjoin_subalgebra) (use P Q in \<open>auto intro: weyl_linear\<close>)
 have closed_swapped: "op_subalgebra (op_adjoin {Q,-P})"
   by (rule op_adjoin_subalgebra) (use Q negP in \<open>auto intro: weyl_linear\<close>)
 have P_original: "P\<in>op_adjoin {P,Q}" and Q_original: "Q\<in>op_adjoin {P,Q}"
   and negP_swapped: "-P\<in>op_adjoin {Q,-P}" and Q_swapped: "Q\<in>op_adjoin {Q,-P}"
   by (auto intro: op_adjoin.generator)
 have negP_original: "-P\<in>op_adjoin {P,Q}"
   using op_adjoin.diff[OF op_adjoin_zero P_original] by simp
 have P_swapped: "P\<in>op_adjoin {Q,-P}"
   using op_adjoin.diff[OF op_adjoin_zero negP_swapped] by simp
 have equal: "op_adjoin {Q,-P}= op_adjoin {P,Q}"
   by (rule equalityI;
       rule op_adjoin_least)
      (use Q_original negP_original closed_original Q_swapped P_swapped closed_swapped in auto)
 show ?thesis using Q negP swapped_exact nongeneration
   by (simp add: is_counterexample_pair_def equal)
qed

lemma leading_weights_sum_of_bracket_one:
 fixes P Q :: "complex poly_operator"
 assumes direction: "is_direction rho sigma" and pair: "is_counterexample_pair P Q"
   and bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 shows "v_degree rho sigma P+v_degree rho sigma Q=rho+sigma"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and exact: "op_comp Q P-op_comp P Q=id"
   using pair by (auto simp: is_counterexample_pair_def)
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have zero: "v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma)=0"
   by (rule exactPair_target_eq_zero_of_leadingPoisson_eq_one[OF P Q sum exact bracket])
 show ?thesis using zero by arith
qed

lemma leading_weights_one_of_bracket_one_sum_two:
 fixes P Q :: "complex poly_operator"
 assumes direction: "is_direction rho sigma" and sum_two: "rho+sigma=2"
   and pair: "is_counterexample_pair P Q"
   and bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 shows "v_degree rho sigma P=1\<and>v_degree rho sigma Q=1"
proof -
 have P_positive: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Q_positive: "0<v_degree rho sigma Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have weights: "v_degree rho sigma P+v_degree rho sigma Q=rho+sigma"
   by (rule leading_weights_sum_of_bracket_one[OF direction pair bracket])
 show ?thesis using P_positive Q_positive weights sum_two by arith
qed

lemma total_degree_one_of_vDeg_one:
 assumes degree: "v_degree 1 1 (T::complex poly_operator)=1"
 shows "total_degree T=1"
proof -
 let ?S = "biv_support (pbw_symbol T)"
 let ?W = "pair_weight 1 1 ` ?S"
 have nonempty: "?S\<noteq>{}"
   using degree by (auto simp: v_degree_def weighted_degree_def)
 have weight_max: "Max ?W=1"
   using degree nonempty by (simp add: v_degree_def weighted_degree_def)
 have total_weight: "pair_weight 1 1 u=int(fst u+snd u)" for u
   by (simp add: pair_weight_def)
 have upper: "fst u+snd u\<le>1" if member: "u\<in>?S" for u
 proof -
   have weight_member: "pair_weight 1 1 u\<in>?W" by (rule imageI[OF member])
   have bound: "pair_weight 1 1 u\<le>Max ?W"
     by (rule Max_ge) (simp, rule weight_member)
   have cast_bound: "int(fst u+snd u)\<le>(1::int)"
     using bound by (simp only: total_weight weight_max)
   show ?thesis using cast_bound by simp
 qed
 have max_member: "Max ?W\<in>?W" by (rule Max_in) (use nonempty in auto)
 obtain u where member: "u\<in>?S" and weight: "pair_weight 1 1 u=1"
   using max_member weight_max by auto
 have sum_one: "fst u+snd u=1" using weight by (simp only: total_weight; simp)
 have image_member: "(\<lambda>u. fst u+snd u) u\<in>(\<lambda>u. fst u+snd u) ` ?S"
   by (rule imageI[OF member])
 have one_image: "1\<in>(\<lambda>u. fst u+snd u) ` ?S"
   using image_member by (simp only: sum_one)
 have one_member: "1\<in>insert 0 ((\<lambda>u. fst u+snd u) ` ?S)"
   by (rule insertI2[OF one_image])
 have finite_set: "finite (insert 0 ((\<lambda>u. fst u+snd u) ` ?S))" by simp
 have bounded: "y\<le>1" if y: "y\<in>insert 0 ((\<lambda>u. fst u+snd u) ` ?S)" for y
 proof (cases "y=0")
   case True then show ?thesis by simp
 next
   case False
   have image: "y\<in>(\<lambda>u. fst u+snd u) ` ?S" using y False by simp
   obtain e where e: "e\<in>?S" and image_value: "y=fst e+snd e" using image by blast
   show ?thesis using upper[OF e] by (simp only: image_value)
 qed
 show ?thesis unfolding total_degree_def
   by (rule Max_eqI[OF finite_set bounded one_member])
qed

lemma bracket_one_diagonal_forces_totalDeg_one:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
   and bracket: "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)=1"
 shows "total_degree P=1\<and>total_degree Q=1"
proof -
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have weights: "v_degree 1 1 P=1\<and>v_degree 1 1 Q=1"
   by (rule leading_weights_one_of_bracket_one_sum_two[OF direction _ pair bracket]) simp
 show ?thesis using weights total_degree_one_of_vDeg_one by blast
qed

lemma bracket_one_diagonal_impossible:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)\<noteq>1"
proof
 assume bracket: "biv_poisson (leading_form 1 1 Q) (leading_form 1 1 P)=1"
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and nongeneration: "op_adjoin {P,Q}\<noteq>weyl_algebra"
   using pair by (auto simp: is_counterexample_pair_def)
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have weights: "v_degree 1 1 P=1\<and>v_degree 1 1 Q=1"
   by (rule leading_weights_one_of_bracket_one_sum_two[OF direction _ pair bracket]) simp
 have total: "total_degree P=1\<and>total_degree Q=1"
   by (rule bracket_one_diagonal_forces_totalDeg_one[OF pair bracket])
 have determinant: "pbw_coeff Q 0 1*pbw_coeff P 1 0-pbw_coeff Q 1 0*pbw_coeff P 0 1=1"
   by (rule affine_determinant_one_of_diagonal_bracket_one[OF P Q conjunct1[OF weights] conjunct2[OF weights] bracket])
 have generated: "op_adjoin {P,Q}=weyl_algebra"
   by (rule affine_pair_generates_of_unit_determinant[OF P Q
      affine_reconstruction_of_totalDeg_one[OF P conjunct1[OF total]]
      affine_reconstruction_of_totalDeg_one[OF Q conjunct2[OF total]] determinant])
 show False using generated nongeneration by contradiction
qed


lemma bracket_one_impossible_of_nonpositive_sigma:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
   and rho: "0<rho" and sigma: "sigma\<le>0"
 shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>1"
proof
 assume bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have P_lower: "rho\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_rho_of_positive_grade[OF pair rho sum])
 have Q_positive: "0<v_degree rho sigma Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have weights: "v_degree rho sigma P+v_degree rho sigma Q=rho+sigma"
   by (rule leading_weights_sum_of_bracket_one[OF direction pair bracket])
 show False using P_lower Q_positive weights sigma by arith
qed

lemma bracket_one_impossible_of_nonpositive_rho:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
   and rho: "rho\<le>0" and sigma: "0<sigma"
 shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>1"
proof
 assume bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have P_lower: "sigma\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_sigma_of_negative_grade[OF pair sigma sum])
 have Q_positive: "0<v_degree rho sigma Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have weights: "v_degree rho sigma P+v_degree rho sigma Q=rho+sigma"
   by (rule leading_weights_sum_of_bracket_one[OF direction pair bracket])
 show False using P_lower Q_positive weights rho by arith
qed

lemma bracket_one_impossible_positive_quadrant:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
   and rho: "0<rho" and sigma: "0<sigma"
 shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>1"
proof
 assume bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have swapped: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have P_rho: "rho\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_rho_of_positive_grade[OF pair rho sum])
 have P_sigma: "sigma\<le>v_degree rho sigma P"
   by (rule counterexample_vDeg_ge_sigma_of_negative_grade[OF pair sigma sum])
 have Q_rho: "rho\<le>v_degree rho sigma Q"
   by (rule counterexample_vDeg_ge_rho_of_positive_grade[OF swapped rho sum])
 have Q_sigma: "sigma\<le>v_degree rho sigma Q"
   by (rule counterexample_vDeg_ge_sigma_of_negative_grade[OF swapped sigma sum])
 have weights: "v_degree rho sigma P+v_degree rho sigma Q=rho+sigma"
   by (rule leading_weights_sum_of_bracket_one[OF direction pair bracket])
 have equal: "rho=sigma" using weights P_rho P_sigma Q_rho Q_sigma by arith
 have primitive: "gcd (nat(abs rho)) (nat(abs sigma))=1"
   using direction by (simp only: is_direction_def; blast)
 have absolute_nat: "nat (abs rho)=1"
   using primitive by (simp only: equal[symmetric] gcd_self; simp)
 have absolute: "abs rho=1"
   using arg_cong[OF absolute_nat, of int] by simp
 have rho_one: "rho=1" using absolute rho by simp
 have sigma_one: "sigma=1" using rho_one equal by simp
 show False using bracket bracket_one_diagonal_impossible[OF pair]
   by (simp only: rho_one sigma_one)
qed

lemma ggv_bracket_one_input_proved:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>1"
proof (cases "rho\<le>0")
 case True
 have sigma: "0<sigma" using direction True by (simp add: is_direction_def; arith)
 show ?thesis by (rule bracket_one_impossible_of_nonpositive_rho[OF pair direction True sigma])
next
 case False
 have rho: "0<rho" using False by arith
 show ?thesis
 proof (cases "sigma\<le>0")
   case True
   show ?thesis by (rule bracket_one_impossible_of_nonpositive_sigma[OF pair direction rho True])
 next
   case False
   have sigma: "0<sigma" using False by arith
   show ?thesis by (rule bracket_one_impossible_positive_quadrant[OF pair direction rho sigma])
 qed
qed

lemma counterexample_leadingPoisson_zero_all_directions:
 fixes P Q :: "complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   and exact: "op_comp Q P-op_comp P Q=id"
   using pair by (auto simp: is_counterexample_pair_def)
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have alternatives: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0\<or>
   biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
   by (rule exactPair_leadingPoisson_zero_or_one[OF P Q sum exact])
 show ?thesis using alternatives ggv_bracket_one_input_proved[OF pair direction] by blast
qed

end
