theory Negative_Face_Adjacency
  imports GGV_Companion_Theory Companion_Endpoint_Geometry Face_Slope_Geometry
    Poisson_Bracket_Structure Bivariate_Weighted_Symbols
begin

text \<open>Common face endpoints and directions, rational face directions, actual face
adjacency, first downward tilt, and negative face boundaries.\<close>

section \<open>Common Face Endpoints\<close>

lemma counterexample_reduced_face_weight_ratio:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "\<exists>n d::nat. 0<n \<and> 0<d \<and> coprime d n \<and>
   nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
proof -
 let ?m="nat(v_degree rho sigma P)" let ?w="nat(v_degree rho sigma Q)"
 let ?g="gcd ?m ?w" let ?d="?m div ?g" let ?n="?w div ?g"
 have m: "0<?m" using counterexample_vDeg_pos_all_directions[OF pair direction] by simp
 have w: "0<?w"
   using counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction]
     by simp
 have g: "0<?g" using m by simp
 have ma: "?g*?d=?m" by (simp add: dvd_mult_div_cancel gcd_dvd1)
 have wn: "?g*?n=?w" by (simp add: dvd_mult_div_cancel gcd_dvd2)
 have d: "0<?d" using ma m by (cases "?d=0") auto
 have n: "0<?n" using wn w by (cases "?n=0") auto
 have primitive: "coprime ?d ?n" by (rule div_gcd_coprime) (use m in auto)
 have products: "?g*(?w*?d)=?g*(?m*?n)"
 proof -
   have "?g*(?w*?d)=?w*(?g*?d)" by (simp only: mult.assoc mult.commute mult.left_commute)
   also have "...=?w*?m" by (simp only: ma)
   also have "...=?m*(?g*?n)" by (simp only: wn; simp only: mult.commute)
   also have "...=?g*(?m*?n)" by (simp only: mult.assoc mult.commute mult.left_commute)
   finally show ?thesis .
 qed
 have gn: "?g\<noteq>0" using g by arith
 have ratio: "?w*?d=?m*?n" using products by (simp only: mult_left_cancel[OF gn])
 show ?thesis by (intro exI[of _ ?n] exI[of _ ?d]) (use n d primitive ratio in blast)
qed

lemma counterexample_common_face_proportional_endpoints:
 fixes P Q::"complex poly_operator" and rho s n d::nat
 assumes pair: "is_counterexample_pair P Q" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)" and n: "0<n" and d: "0<d"
   and primitive: "coprime d n"
   and ratio: "nat(v_degree (int rho) (-int s) Q)*d=nat(v_degree (int rho) (-int s) P)*n"
 shows "\<exists>u v r t::nat.
 (d*u,d*v)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (n*u,n*v)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (d*r,d*t)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (n*r,n*t)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). d*r\<le>fst e \<and> fst e\<le>d*u) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) Q). n*r\<le>fst e \<and> fst e\<le>n*u)"
proof -
 obtain S nu mu degree where S: "S\<noteq>0" and nu: "nu\<noteq>0" and mu: "mu\<noteq>0"
   and hom: "weighted_homogeneous (int rho) (-int s) degree S"
   and Pshape: "leading_form (int rho) (-int s) P=[:[:nu:]:]*S^d"
   and Qshape: "leading_form (int rho) (-int s) Q=[:[:mu:]:]*S^n"
   using counterexample_leading_faces_homogeneous_common_root[OF pair direction n d primitive ratio]
     by blast
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair by (auto simp: is_counterexample_pair_def)
 have homogeneous: "pair_weight (int rho) (-int s) e=degree" if "e\<in>biv_support S" for e
   using hom that by (simp add: weighted_homogeneous_def)
 have nonempty: "biv_support S\<noteq>{}" using S by simp
 have max_member: "Max(fst ` biv_support S)\<in>fst ` biv_support S"
   by (rule Max_in) (use nonempty in auto)
 have min_member: "Min(fst ` biv_support S)\<in>fst ` biv_support S"
   by (rule Min_in) (use nonempty in auto)
 obtain u v where endpt: "(u,v)\<in>biv_support S" and ux: "u=Max(fst ` biv_support S)"
   using max_member by (auto simp: image_iff)
 obtain r t where start: "(r,t)\<in>biv_support S" and rx: "r=Min(fst ` biv_support S)"
   using min_member by (auto simp: image_iff)
 have maximum: "fst e\<le>u" if "e\<in>biv_support S" for e
   unfolding ux by (rule Max_ge) (simp, rule imageI[OF that])
 have minimum: "r\<le>fst e" if "e\<in>biv_support S" for e
   unfolding rx by (rule Min_le) (simp, rule imageI[OF that])
 have Pface: "leading_form (int rho) (-int s) P=smult [:nu:] (S^d)" using Pshape by simp
 have Qface: "leading_form (int rho) (-int s) Q=smult [:mu:] (S^n)" using Qshape by simp
 have Pd: "(d*u,d*v)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (d*r,d*t)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). fst e\<le>d*u) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). d*r\<le>fst e)"
   by (rule leadingFace_power_endpoint_pair[OF P S nu s homogeneous endpt start maximum minimum Pface])
 have Qd: "(n*u,n*v)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (n*r,n*t)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) Q). fst e\<le>n*u) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) Q). n*r\<le>fst e)"
   by (rule leadingFace_power_endpoint_pair[OF Q S mu s homogeneous endpt start maximum minimum Qface])
 show ?thesis by (intro exI[of _ u] exI[of _ v] exI[of _ r] exI[of _ t]) (use Pd Qd in blast)
qed

lemma counterexample_strict_negative_face_proportional_endpoints:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes pair: "is_counterexample_pair P Q" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
 shows "\<exists>n d u v r t::nat. 0<n \<and> 0<d \<and> coprime d n \<and>
 (d*u,d*v)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (n*u,n*v)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (d*r,d*t)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (n*r,n*t)\<in>biv_support(leading_form (int rho) (-int s) Q) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). d*r\<le>fst e \<and> fst e\<le>d*u) \<and>
 (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) Q). n*r\<le>fst e \<and> fst e\<le>n*u)"
proof -
 obtain n d where n: "0<n" and d: "0<d" and primitive: "coprime d n"
   and ratio: "nat(v_degree (int rho) (-int s) Q)*d=nat(v_degree (int rho) (-int s) P)*n"
   using counterexample_reduced_face_weight_ratio[OF pair direction] by blast
 show ?thesis
   using n d primitive
     counterexample_common_face_proportional_endpoints[OF pair s direction n d primitive ratio]
     by blast
qed

section \<open>Common Face Directions\<close>

lemma negative_face_distinct_x:
 fixes P::"complex poly_operator" and rho s::nat
 assumes s: "0<s" and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and b: "b\<in>biv_support(leading_form (int rho) (-int s) P)" and distinct: "a\<noteq>b"
 shows "fst a\<noteq>fst b"
proof
 assume x: "fst a=fst b"
 have weight: "pair_weight (int rho) (-int s) a=pair_weight (int rho) (-int s) b"
   using a b by (simp add: leading_form_def weighted_component_support)
 have product: "int s*(int(snd a)-int(snd b))=0"
 proof -
   have "int s*(int(snd a)-int(snd b))=
     pair_weight (int rho) (-int s) b-pair_weight (int rho) (-int s) a"
     by (simp add: pair_weight_def x algebra_simps)
   also have "...=0" by (simp only: weight diff_self)
   finally show ?thesis .
 qed
 have y: "snd a=snd b" using product s by auto
 show False using distinct x y by (simp add: prod_eq_iff)
qed

lemma counterexample_negative_face_direction_of_first:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes pair: "is_counterexample_pair P Q" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)" and face: "in_direction (int rho) (-int s) P"
 shows "in_direction (int rho) (-int s) Q"
proof -
 obtain n d u v r t::nat where n: "0<n" and d: "0<d"
   and Pend: "(d*u,d*v)\<in>biv_support(leading_form (int rho) (-int s) P)"
   and Qend: "(n*u,n*v)\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and Pstart: "(d*r,d*t)\<in>biv_support(leading_form (int rho) (-int s) P)"
   and Qstart: "(n*r,n*t)\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and Pbounds: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). d*r\<le>fst e \<and> fst e\<le>d*u"
   using counterexample_strict_negative_face_proportional_endpoints[OF pair s direction] by blast
 have less: "r<u"
 proof (rule ccontr)
   assume no: "\<not>r<u"
   have endpoint_bound: "d*r\<le>d*u"
     using bspec[OF Pbounds Pstart] by (simp only: fst_conv; blast)
   have le: "r\<le>u" using endpoint_bound d by simp
   have equal: "r=u" using no le by arith
   have all_equal: "a=b" if a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
     and b: "b\<in>biv_support(leading_form (int rho) (-int s) P)" for a b
   proof (rule ccontr)
     assume "a\<noteq>b"
     have distinct: "fst a\<noteq>fst b" by (rule negative_face_distinct_x[OF s a b \<open>a\<noteq>b\<close>])
     have abounds: "d*u\<le>fst a \<and> fst a\<le>d*u"
       using bspec[OF Pbounds a] by (simp only: equal)
     have bbounds: "d*u\<le>fst b \<and> fst b\<le>d*u"
       using bspec[OF Pbounds b] by (simp only: equal)
     have ax: "fst a=d*u" using abounds by arith
     have bx: "fst b=d*u" using bbounds by arith
     have same_x: "fst a=fst b" by (rule trans[OF ax bx[symmetric]])
     show False by (rule notE[OF distinct same_x])
   qed
   have small: "card(biv_support(leading_form (int rho) (-int s) P))\<le>Suc 0"
     by (rule iffD2[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (int rho) (-int s) P)", OF finite_biv_support]])
        (use all_equal in blast)
   show False using face small by (simp add: in_direction_def)
 qed
 have distinct: "(n*r,n*t)\<noteq>(n*u,n*v)" using less n by auto
 have large: "1<card(biv_support(leading_form (int rho) (-int s) Q))"
 proof (rule ccontr)
   assume "\<not>1<card(biv_support(leading_form (int rho) (-int s) Q))"
   then have small: "card(biv_support(leading_form (int rho) (-int s) Q))\<le>Suc 0" by arith
   have same: "\<forall>a\<in>biv_support(leading_form (int rho) (-int s) Q).
     \<forall>b\<in>biv_support(leading_form (int rho) (-int s) Q). a=b"
     by (rule iffD1[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (int rho) (-int s) Q)", OF finite_biv_support] small])
   show False using same Qstart Qend distinct by blast
 qed
 show ?thesis by (simp only: in_direction_def; rule large)
qed

lemma counterexample_strict_negative_InDir_mate:
 fixes P Q::"complex poly_operator" and rho sigma::int
 assumes pair: "is_counterexample_pair P Q"
   and direction: "is_direction rho sigma" and sigma: "sigma<0"
   and face: "in_direction rho sigma P"
 shows "in_direction rho sigma Q"
proof -
 have rho: "0<rho" using direction sigma by (simp add: is_direction_def; arith)
 have r: "int(nat rho)=rho" using rho by simp
 have s: "int(nat(-sigma))=-sigma" using sigma by simp
 have sp: "0<nat(-sigma)" using sigma by simp
 show ?thesis
   using counterexample_negative_face_direction_of_first[where rho="nat rho" and s="nat(-sigma)", OF pair sp]
   direction face by (simp only: r s minus_minus)
qed

lemma leadingForm_support_neg_A1:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "biv_support(leading_form rho sigma (-P))=biv_support(leading_form rho sigma P)"
proof -
 have symbol: "pbw_symbol(-P)=-pbw_symbol P"
   using weyl_symbol_sub[of 0 P] P by (simp add: weyl_algebra_def)
 have support: "biv_support(pbw_symbol(-P))=biv_support(pbw_symbol P)"
   by (simp add: symbol biv_support_def biv_coeff_def)
 have degree: "v_degree rho sigma (-P)=v_degree rho sigma P"
   by (simp add: v_degree_def weighted_degree_def support)
 show ?thesis by (simp add: leading_form_def weighted_component_support support degree)
qed

lemma counterexample_strict_negative_InDir_iff:
 fixes P Q::"complex poly_operator" and rho sigma::int
 assumes pair: "is_counterexample_pair P Q"
   and direction: "is_direction rho sigma" and sigma: "sigma<0"
 shows "in_direction rho sigma P \<longleftrightarrow> in_direction rho sigma Q"
proof
 assume face: "in_direction rho sigma P"
 show "in_direction rho sigma Q"
   by (rule counterexample_strict_negative_InDir_mate[OF pair direction sigma face])
next
 assume face: "in_direction rho sigma Q"
 have swap: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have mapped: "in_direction rho sigma (-P)"
   by (rule counterexample_strict_negative_InDir_mate[OF swap direction sigma face])
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 show "in_direction rho sigma P" using mapped
   by (simp only: in_direction_def leadingForm_support_neg_A1[OF P])
qed

lemma counterexample_strict_negative_direction_sets_eq:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "{v::int\<times>int. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) P}=
   {v::int\<times>int. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) Q}"
proof (rule Set.set_eqI)
 fix v
 show "v\<in>{v. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) P} \<longleftrightarrow>
   v\<in>{v. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) Q}"
 proof (cases "is_direction (fst v)(snd v) \<and> snd v<0")
  case True
  then have direction: "is_direction (fst v)(snd v)" and sigma: "snd v<0" by auto
  have equivalent: "in_direction (fst v)(snd v) P\<longleftrightarrow>in_direction (fst v)(snd v) Q"
    by (rule counterexample_strict_negative_InDir_iff[OF pair direction sigma])
  show ?thesis by (simp only: mem_Collect_eq equivalent)
 next
  case False then show ?thesis by auto
 qed
qed

lemma ggv_ordered_negative_slopes_eq:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "ggv_ordered_negative_face_slopes P=ggv_ordered_negative_face_slopes Q"
proof -
 have directions: "ggv_negative_primitive_directions P=ggv_negative_primitive_directions Q"
   unfolding ggv_negative_primitive_directions_def
     by (rule counterexample_strict_negative_direction_sets_eq[OF pair])
 show ?thesis
   by (simp only: ggv_ordered_negative_face_slopes_def ggv_negative_primitive_slopes_def directions)
qed

section \<open>Rational Face Direction\<close>

definition rational_numerator::"rat \<Rightarrow> int" where "rational_numerator t=fst(quotient_of t)"
definition rational_denominator::"rat \<Rightarrow> int" where "rational_denominator t=snd(quotient_of t)"
lemma rational_direction_quotient:
 "quotient_of t=(rational_numerator t,rational_denominator t)"
 by (simp add: rational_numerator_def rational_denominator_def)
lemma rational_denominator_positive:
 "0<rational_denominator t" by (rule quotient_of_denom_pos[OF rational_direction_quotient])
lemma rational_direction_ratio:
 "(of_int(rational_numerator t)/ of_int(rational_denominator t)::rat)=t"
 by (rule sym, rule quotient_of_div[OF rational_direction_quotient])
lemma rational_direction_coprime:
 "coprime (rational_denominator t) (rational_numerator t)"
 using quotient_of_coprime[OF rational_direction_quotient] by (simp add: coprime_commute)

lemma rationalSlope_primitive_negative_direction:
 fixes t::rat
 assumes left: "-1<t" and right: "t<0"
 shows "is_direction (rational_denominator t) (rational_numerator t) \<and>
   0<rational_denominator t \<and> rational_numerator t<0 \<and>
   (of_int(rational_numerator t)/ of_int(rational_denominator t)::rat)=t"
proof -
 have positive: "(0::rat)< of_int(rational_denominator t)"
   using rational_denominator_positive[of t] by simp
 have right_ratio: "(of_int(rational_numerator t)/ of_int(rational_denominator t)::rat)<0"
   using right by (simp only: rational_direction_ratio)
 have numerator: "rational_numerator t<0" using right_ratio positive by (simp add: divide_less_eq)
 have left_ratio: "(-1::rat)< of_int(rational_numerator t)/ of_int(rational_denominator t)"
   using left by (simp only: rational_direction_ratio)
 have sum: "0<rational_denominator t+rational_numerator t"
 proof -
   have "(0::rat)< of_int(rational_denominator t)+ of_int(rational_numerator t)"
     using left_ratio positive by (simp add: less_divide_eq; linarith)
   then show ?thesis by simp
 qed
 have primitive: "gcd (nat(abs(rational_denominator t))) (nat(abs(rational_numerator t)))=1"
   using rational_direction_coprime[of t] by (simp add: coprime_iff_gcd_eq_1[symmetric])
 show ?thesis
   using primitive sum numerator rational_denominator_positive[of t] rational_direction_ratio[of t]
   by (simp add: is_direction_def)
qed

lemma rationalSlope_maximizer_mem_leadingForm:
 fixes P::"complex poly_operator" and t::rat
 assumes a: "a\<in>biv_support(pbw_symbol P)"
   and maximal:
     "\<And>b. b\<in>biv_support(pbw_symbol P) \<Longrightarrow> rationalNewtonWeight t b\<le>rationalNewtonWeight t a"
 shows "a\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
 by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="rational_denominator t" and sigma="rational_numerator t", OF rational_denominator_positive]
   rational_direction_ratio; rule conjI[OF a]; use maximal in blast)

lemma rationalSlope_two_maximizers_mem_ordered_negative_slopes:
 fixes P::"complex poly_operator" and t::rat
 assumes left: "-1<t" and right: "t<0" and a: "a\<in>biv_support(pbw_symbol P)"
   and b: "b\<in>biv_support(pbw_symbol P)"
   and maximal:
     "\<And>p. p\<in>biv_support(pbw_symbol P) \<Longrightarrow> rationalNewtonWeight t p\<le>rationalNewtonWeight t a"
   and tie: "rationalNewtonWeight t b=rationalNewtonWeight t a" and distinct: "a\<noteq>b"
 shows "is_direction (rational_denominator t) (rational_numerator t) \<and>
   in_direction (rational_denominator t) (rational_numerator t) P \<and>
   t\<in>set(ggv_ordered_negative_face_slopes P)"
proof -
 have direction: "is_direction (rational_denominator t) (rational_numerator t)"
   and rho: "0<rational_denominator t" and sigma: "rational_numerator t<0"
   using rationalSlope_primitive_negative_direction[OF left right] by auto
 have aface: "a\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
   by (rule rationalSlope_maximizer_mem_leadingForm[OF a maximal])
 have bmax: "rationalNewtonWeight t p\<le>rationalNewtonWeight t b"
   if "p\<in>biv_support(pbw_symbol P)" for p
   using maximal[OF that] tie by simp
 have bface: "b\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
   by (rule rationalSlope_maximizer_mem_leadingForm[OF b bmax])
 have large: "1<card(biv_support(leading_form (rational_denominator t) (rational_numerator t) P))"
 proof (rule ccontr)
   assume "\<not>1<card(biv_support(leading_form (rational_denominator t) (rational_numerator t) P))"
   then have small:
     "card(biv_support(leading_form (rational_denominator t) (rational_numerator t) P))\<le>Suc 0"
     by arith
   have same: "\<forall>x\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P).
     \<forall>y\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P). x=y"
     by (rule iffD1[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (rational_denominator t) (rational_numerator t) P)", OF finite_biv_support] small])
   show False using same aface bface distinct by blast
 qed
 have face: "in_direction (rational_denominator t) (rational_numerator t) P"
   by (simp only: in_direction_def; rule large)
 have entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
   by (simp only: mem_ggvOrderedNegativeFaceSlopes_iff;
       intro bexI[of _ "(rational_denominator t,rational_numerator t)"])
     (use direction rho sigma face rational_direction_ratio[of t]
         in \<open>auto simp: ggv_negative_primitive_directions_def\<close>)
 show ?thesis using direction face entry by blast
qed

lemma ggv_ordered_negative_entry_canonical_face:
 fixes P::"complex poly_operator" and t::rat
 assumes entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
 shows "is_direction (rational_denominator t) (rational_numerator t) \<and>
   0<rational_denominator t \<and> rational_numerator t<0 \<and>
   in_direction (rational_denominator t) (rational_numerator t) P"
proof -
 have left: "-1<t" and right: "t<0" using ggv_ordered_negative_slope_bounds[OF entry] by auto
 have canon: "is_direction (rational_denominator t) (rational_numerator t)"
   and rp: "0<rational_denominator t" and sn: "rational_numerator t<0"
   using rationalSlope_primitive_negative_direction[OF left right] by auto
 obtain v where v: "v\<in>ggv_negative_primitive_directions P" and ratio: "t=(of_int(snd v)/ of_int(fst v)::rat)"
   using entry by (simp only: mem_ggvOrderedNegativeFaceSlopes_iff; blast)
 have direction: "is_direction (fst v)(snd v)" and rho:
   "0<fst v" and face: "in_direction (fst v)(snd v) P"
   using v by (auto simp: ggv_negative_primitive_directions_def)
 have eq:
   "(of_int(snd v)/ of_int(fst v)::rat)= of_int(rational_numerator t)/ of_int(rational_denominator t)"
   using ratio rational_direction_ratio[of t] by simp
 have normalized: "fst v=rational_denominator t \<and> snd v=rational_numerator t"
   by (rule ggv_primitive_negative_normal_unique[OF direction canon rho rp eq])
 show ?thesis using canon rp sn face normalized by auto
qed

lemma ggv_ordered_negative_entry_nat_face:
 fixes P::"complex poly_operator" and t::rat
 assumes entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
 shows "\<exists>rho s::nat. 0<rho \<and> 0<s \<and> is_direction (int rho) (-int s) \<and>
   in_direction (int rho) (-int s) P \<and> t=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   int rho=rational_denominator t \<and> -int s=rational_numerator t"
proof -
 have direction: "is_direction (rational_denominator t) (rational_numerator t)"
   and rho: "0<rational_denominator t" and sigma: "rational_numerator t<0"
   and face: "in_direction (rational_denominator t) (rational_numerator t) P"
   using ggv_ordered_negative_entry_canonical_face[OF entry] by auto
 let ?r="nat(rational_denominator t)" let ?s="nat(-rational_numerator t)"
 have rc: "int ?r=rational_denominator t" using rho by simp
 have sc: "-int ?s=rational_numerator t" using sigma by simp
 show ?thesis by (intro exI[of _ ?r] exI[of _ ?s])
   (use rho sigma direction face rational_direction_ratio[of t] in \<open>simp add: rc sc\<close>)
qed

section \<open>Actual Face Adjacency\<close>

lemma sortedLT_next_le_of_mem_gt:
 fixes l::"rat list"
 assumes sorted: "sorted_wrt (<) l" and j: "j+1<length l"
   and member: "u\<in>set l" and gt: "l!j<u"
 shows "l!(j+1)\<le>u"
proof -
 obtain k where k: "k<length l" and eq: "l!k=u" using member by (simp only: in_set_conv_nth; blast)
 have jk: "j<k"
 proof (rule ccontr)
   assume "\<not>j<k"
   then have le: "k\<le>j" by arith
   have order: "l!k\<le>l!j"
     by (rule sorted_nth_mono) (use sorted j le in \<open>auto simp: strict_sorted_iff\<close>)
   show False using order eq gt by arith
 qed
 have "l!(j+1)\<le>l!k" by (rule sorted_nth_mono) (use sorted k jk in \<open>auto simp: strict_sorted_iff\<close>)
 then show ?thesis by (simp only: eq)
qed

lemma sortedLT_first_le_mem:
 fixes l::"rat list"
 assumes sorted: "sorted_wrt (<) l" and nonempty: "0<length l" and member: "u\<in>set l"
 shows "l!0\<le>u"
proof -
 obtain k where k: "k<length l" and eq: "l!k=u" using member by (simp only: in_set_conv_nth; blast)
 have "l!0\<le>l!k" by (rule sorted_nth_mono) (use sorted k in \<open>auto simp: strict_sorted_iff\<close>)
 then show ?thesis by (simp only: eq)
qed

lemma sortedLT_mem_le_last:
 fixes l::"rat list"
 assumes sorted: "sorted_wrt (<) l" and j: "j+1=length l" and member: "u\<in>set l"
 shows "u\<le>l!j"
proof -
 obtain k where k: "k<length l" and eq: "l!k=u" using member by (simp only: in_set_conv_nth; blast)
 have sorted_le: "sorted l" using sorted by (simp only: strict_sorted_iff; blast)
 have kj: "k\<le>j" using k j by arith
 have jbound: "j<length l" using j by arith
 have "l!k\<le>l!j" by (rule sorted_nth_mono[OF sorted_le kj jbound])
 then show ?thesis by (simp only: eq)
qed

lemma leadingFace_points_ordered_by_rational_slope:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and slope: "(of_int sigma1/ of_int rho1::rat)< of_int sigma2/ of_int rho2"
   and a: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and b: "b\<in>biv_support(leading_form rho2 sigma2 P)"
 shows "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
proof -
 let ?t1="(of_int sigma1/ of_int rho1::rat)" let ?t2="(of_int sigma2/ of_int rho2::rat)"
 have araw: "a\<in>biv_support(pbw_symbol P)" and eraw: "b\<in>biv_support(pbw_symbol P)"
   using a b by (auto simp: leading_form_def weighted_component_support)
 have amax: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight ?t1 p\<le>rationalNewtonWeight ?t1 a"
   using a by (simp only: leadingForm_mem_iff_rational_slope[OF rho1]; blast)
 have bmax: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight ?t2 p\<le>rationalNewtonWeight ?t2 b"
   using b by (simp only: leadingForm_mem_iff_rational_slope[OF rho2]; blast)
 have ab: "rationalNewtonWeight ?t1 b\<le>rationalNewtonWeight ?t1 a" using amax eraw by blast
 have ba: "rationalNewtonWeight ?t2 a\<le>rationalNewtonWeight ?t2 b" using bmax araw by blast
 have y: "snd a\<le>snd b"
 proof (rule ccontr)
   assume "\<not>snd a\<le>snd b" then have reverse: "snd b<snd a" by arith
   have positive: "0<(?t2-?t1)*(of_nat(snd a)- of_nat(snd b))"
     by (rule mult_pos_pos) (use slope reverse in auto)
   show False using positive ab ba by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
 qed
 have same: "a=b" if eq: "snd a=snd b"
 proof -
   have cast: "(of_nat(fst a)::rat)= of_nat(fst b)"
     using ab ba eq by (simp add: rationalNewtonWeight_def; linarith)
   have x: "fst a=fst b" using cast by simp
   show ?thesis using x eq by (simp add: prod_eq_iff)
 qed
 show ?thesis using y same by blast
qed

lemma leadingFace_exists_intermediate_actual_negative_face:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and left: "-1<(of_int sigma1/ of_int rho1::rat)" and right: "(of_int sigma2/ of_int rho2::rat)<0"
   and a: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and b: "b\<in>biv_support(leading_form rho2 sigma2 P)"
   and last: "\<And>p. p\<in>biv_support(leading_form rho1 sigma1 P) \<Longrightarrow> snd p\<le>snd a"
   and higher: "snd a<snd b"
 shows "\<exists>t::rat. of_int sigma1/ of_int rho1<t \<and> t\<le> of_int sigma2/ of_int rho2 \<and>
   t\<in>set(ggv_ordered_negative_face_slopes P) \<and>
   a\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P) \<and>
   (\<exists>c\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P). snd a<snd c)"
proof -
 let ?t1="(of_int sigma1/ of_int rho1::rat)" let ?t2="(of_int sigma2/ of_int rho2::rat)"
 have araw: "a\<in>biv_support(pbw_symbol P)" using a
   by (simp add: leading_form_def weighted_component_support)
 have braw: "b\<in>biv_support(pbw_symbol P)" and bmax:
   "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight ?t2 p\<le>rationalNewtonWeight ?t2 b"
   using b by (simp only: leadingForm_mem_iff_rational_slope[OF rho2]; blast)+
 have above: "\<exists>p\<in>biv_support(pbw_symbol P). snd a<snd p" using braw higher by blast
 obtain t c where after: "?t1<t"
   and maximal: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a"
   and c: "c\<in>biv_support(pbw_symbol P)" and higherc: "snd a<snd c"
   and tie: "rationalNewtonWeight t c=rationalNewtonWeight t a"
   using leadingFace_exists_first_upward_tilt[OF rho1 a last above] by blast
 have later: "rationalNewtonWeight ?t2 a\<le>rationalNewtonWeight ?t2 b" using bmax araw by blast
 have before: "t\<le>?t2"
 proof (rule ccontr)
   assume "\<not>t\<le>?t2" then have greater: "?t2<t" by arith
   have positive: "0<(t-?t2)*(of_nat(snd b)- of_nat(snd a))"
     by (rule mult_pos_pos) (use greater higher in auto)
   have first: "rationalNewtonWeight t b\<le>rationalNewtonWeight t a" using maximal braw by blast
   show False using first later positive
     by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
 qed
 have lt: "-1<t" using left after by arith
 have rt: "t<0" using before right by arith
 have distinct: "a\<noteq>c" using higherc by auto
 have entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
   using rationalSlope_two_maximizers_mem_ordered_negative_slopes[OF lt rt araw c _ tie distinct]
     maximal
     by blast
 have aface: "a\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
   by (rule rationalSlope_maximizer_mem_leadingForm[OF araw]) (use maximal in blast)
 have cmax: "rationalNewtonWeight t p\<le>rationalNewtonWeight t c"
   if "p\<in>biv_support(pbw_symbol P)" for p using maximal that tie by simp
 have cface: "c\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
   by (rule rationalSlope_maximizer_mem_leadingForm[OF c cmax])
 show ?thesis using after before entry aface cface higherc by blast
qed

lemma leadingFace_last_point_mem_next_face:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and left: "-1<(of_int sigma1/ of_int rho1::rat)" and right: "(of_int sigma2/ of_int rho2::rat)<0"
   and a: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and b: "b\<in>biv_support(leading_form rho2 sigma2 P)"
   and last: "\<And>p. p\<in>biv_support(leading_form rho1 sigma1 P) \<Longrightarrow> snd p\<le>snd a" and higher: "snd a<snd b"
   and adjacent_bound:
     "\<And>u. u\<in>set(ggv_ordered_negative_face_slopes P) \<Longrightarrow> of_int sigma1/ of_int rho1<u \<Longrightarrow> of_int sigma2/ of_int rho2\<le>u"
 shows "a\<in>biv_support(leading_form rho2 sigma2 P)"
proof -
 obtain t where after: "(of_int sigma1/ of_int rho1::rat)<t" and before: "t\<le> of_int sigma2/ of_int rho2"
   and entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
   and aface: "a\<in>biv_support(leading_form (rational_denominator t) (rational_numerator t) P)"
   using leadingFace_exists_intermediate_actual_negative_face[OF rho1 rho2 left right a b last higher]
     by blast
 have eq: "t=(of_int sigma2/ of_int rho2::rat)" using before adjacent_bound[OF entry after] by arith
 have raw: "a\<in>biv_support(pbw_symbol P) \<and> (\<forall>p\<in>biv_support(pbw_symbol P).
   rationalNewtonWeight (of_int(rational_numerator t)/ of_int(rational_denominator t)) p\<le>
   rationalNewtonWeight (of_int(rational_numerator t)/ of_int(rational_denominator t)) a)"
   by (rule iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho="rational_denominator t" and sigma="rational_numerator t" and a=a, OF rational_denominator_positive] aface])
 have raw_support: "a\<in>biv_support(pbw_symbol P)" by (rule conjunct1[OF raw])
 have raw_maximum: "\<forall>p\<in>biv_support(pbw_symbol P).
   rationalNewtonWeight (of_int(rational_numerator t)/ of_int(rational_denominator t)) p\<le>
   rationalNewtonWeight (of_int(rational_numerator t)/ of_int(rational_denominator t)) a"
   by (rule conjunct2[OF raw])
 have maximum: "\<forall>p\<in>biv_support(pbw_symbol P).
   rationalNewtonWeight (of_int sigma2/ of_int rho2) p\<le>rationalNewtonWeight (of_int sigma2/ of_int rho2) a"
   using raw_maximum by (simp only: rational_direction_ratio eq)
 have data: "a\<in>biv_support(pbw_symbol P) \<and> (\<forall>p\<in>biv_support(pbw_symbol P).
   rationalNewtonWeight (of_int sigma2/ of_int rho2) p\<le>rationalNewtonWeight (of_int sigma2/ of_int rho2) a)"
   by (rule conjI[OF raw_support maximum])
 show ?thesis
   by (rule iffD2[OF leadingForm_mem_iff_rational_slope[where P=P and rho=rho2 and sigma=sigma2 and a=a, OF rho2] data])
qed

lemma leadingFace_last_point_mem_successor_list_face:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and left: "-1<(of_int sigma1/ of_int rho1::rat)" and right: "(of_int sigma2/ of_int rho2::rat)<0"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
   and first: "ggv_ordered_negative_face_slopes P!j=(of_int sigma1/ of_int rho1::rat)"
   and second: "ggv_ordered_negative_face_slopes P!(j+1)=(of_int sigma2/ of_int rho2::rat)"
   and a: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and b: "b\<in>biv_support(leading_form rho2 sigma2 P)"
   and last: "\<And>p. p\<in>biv_support(leading_form rho1 sigma1 P) \<Longrightarrow> snd p\<le>snd a"
 shows "a\<in>biv_support(leading_form rho2 sigma2 P)"
proof -
 have step: "ggv_ordered_negative_face_slopes P!j<ggv_ordered_negative_face_slopes P!(j+1)"
   by (rule sorted_wrt_nth_less[OF ggv_ordered_negative_slopes_strict]) (use index in auto)
 have slope: "(of_int sigma1/ of_int rho1::rat)< of_int sigma2/ of_int rho2"
   using step by (simp only: first second)
 have order: "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
   by (rule leadingFace_points_ordered_by_rational_slope[OF rho1 rho2 slope a b])
 show ?thesis
 proof (cases "snd a<snd b")
   case True
   have successor_bound: "(of_int sigma2/ of_int rho2::rat)\<le>u"
     if entry: "u\<in>set(ggv_ordered_negative_face_slopes P)"
     and after: "(of_int sigma1/ of_int rho1::rat)<u" for u
   proof -
     have gt: "ggv_ordered_negative_face_slopes P!j<u" using after by (simp only: first)
     have "ggv_ordered_negative_face_slopes P!(j+1)\<le>u"
       by (rule sortedLT_next_le_of_mem_gt[OF ggv_ordered_negative_slopes_strict index entry gt])
     then show ?thesis by (simp only: second)
   qed
   show ?thesis
     by (rule leadingFace_last_point_mem_next_face[OF rho1 rho2 left right a b last True successor_bound])
 next
   case False
   have "a=b" using order False by auto
   then show ?thesis using b by simp
 qed
qed

lemma leadingFace_successor_shared_endpoint:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and left: "-1<(of_int sigma1/ of_int rho1::rat)" and right: "(of_int sigma2/ of_int rho2::rat)<0"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
   and first: "ggv_ordered_negative_face_slopes P!j=(of_int sigma1/ of_int rho1::rat)"
   and second: "ggv_ordered_negative_face_slopes P!(j+1)=(of_int sigma2/ of_int rho2::rat)"
   and face1: "in_direction rho1 sigma1 P" and face2: "in_direction rho2 sigma2 P"
 shows "\<exists>a. a\<in>biv_support(leading_form rho1 sigma1 P) \<and>
   a\<in>biv_support(leading_form rho2 sigma2 P) \<and>
   (\<forall>p\<in>biv_support(leading_form rho1 sigma1 P). snd p\<le>snd a) \<and>
   (\<forall>q\<in>biv_support(leading_form rho2 sigma2 P). snd a\<le>snd q)"
proof -
 let ?S1="biv_support(leading_form rho1 sigma1 P)" let ?S2="biv_support(leading_form rho2 sigma2 P)"
 have nonempty1: "?S1\<noteq>{}" and nonempty2: "?S2\<noteq>{}" using face1 face2 by (auto simp: in_direction_def)
 have attained: "Max(snd ` ?S1)\<in>snd ` ?S1" by (rule Max_in) (use nonempty1 in auto)
 obtain a where max_eq: "Max(snd ` ?S1)=snd a" and a: "a\<in>?S1"
   using attained by (rule imageE)
 have ax: "snd a=Max(snd ` ?S1)" by (rule sym[OF max_eq])
 have last: "snd p\<le>snd a" if "p\<in>?S1" for p unfolding ax
   by (rule Max_ge) (simp, rule imageI[OF that])
 obtain b where b: "b\<in>?S2" using nonempty2 by blast
 have aface: "a\<in>?S2"
   by (rule leadingFace_last_point_mem_successor_list_face[OF rho1 rho2 left right index first second a b last])
 have step: "ggv_ordered_negative_face_slopes P!j<ggv_ordered_negative_face_slopes P!(j+1)"
   by (rule sorted_wrt_nth_less[OF ggv_ordered_negative_slopes_strict]) (use index in auto)
 have slope: "(of_int sigma1/ of_int rho1::rat)< of_int sigma2/ of_int rho2"
   using step by (simp only: first second)
 have minimum: "snd a\<le>snd q" if "q\<in>?S2" for q
   by (rule conjunct1[OF leadingFace_points_ordered_by_rational_slope[OF rho1 rho2 slope a that]])
 show ?thesis
 proof (rule exI[where x=a], intro conjI)
   show "a\<in>?S1" by (rule a)
   show "a\<in>?S2" by (rule aface)
   show "\<forall>p\<in>?S1. snd p\<le>snd a" by (rule ballI, rule last)
   show "\<forall>q\<in>?S2. snd a\<le>snd q" by (rule ballI, rule minimum)
 qed
qed

section \<open>First Downward Tilt\<close>

lemma finiteSupport_exists_first_downward_tilt:
 fixes S::"'a set" and y::"'a\<Rightarrow>nat" and w::"'a\<Rightarrow>rat" and V::rat and m::nat
 assumes finite: "finite S" and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
   and start: "\<And>p. p\<in>S \<Longrightarrow> w p=V \<Longrightarrow> m\<le>y p"
   and below: "\<exists>p\<in>S. y p<m"
 shows "\<exists>delta::rat. 0<delta \<and> (\<forall>p\<in>S. w p-delta* of_nat(y p)\<le>V-delta* of_nat m) \<and>
   (\<exists>b\<in>S. y b<m \<and> w b-delta* of_nat(y b)=V-delta* of_nat m)"
proof -
 let ?N="Max(insert m (y ` S))"
 have fN: "finite(insert m (y ` S))" using finite by simp
 have mN: "m\<le>?N" by (rule Max_ge[OF fN]) simp
 have yN: "y p\<le>?N" if "p\<in>S" for p by (rule Max_ge[OF fN]) (rule insertI2, rule imageI[OF that])
 have endpoint: "?N-y p\<le>?N-m" if p: "p\<in>S" and equal: "w p=V" for p
   using start[OF p equal] by arith
 have above: "\<exists>p\<in>S. ?N-m<?N-y p"
 proof -
   obtain p where p: "p\<in>S" and lower: "y p<m" using below by blast
   have "?N-m<?N-y p" using lower mN by arith
   then show ?thesis using p by blast
 qed
 obtain delta b where positive: "0<delta"
   and bound: "\<forall>p\<in>S. w p+delta* of_nat(?N-y p)\<le>V+delta* of_nat(?N-m)"
   and b: "b\<in>S" and lower: "?N-m<?N-y b"
   and tie: "w b+delta* of_nat(?N-y b)=V+delta* of_nat(?N-m)"
   using finiteSupport_exists_first_upward_tilt[where S=S and w=w and V=V
     and y="\<lambda>p. ?N-y p" and M="?N-m", OF finite top endpoint above] by blast
 have castm: "(of_nat(?N-m)::rat)= of_nat ?N- of_nat m" by (rule of_nat_diff[OF mN])
 have castp: "(of_nat(?N-y p)::rat)= of_nat ?N- of_nat(y p)" if "p\<in>S" for p
   by (rule of_nat_diff[OF yN[OF that]])
 have answer: "w p-delta* of_nat(y p)\<le>V-delta* of_nat m" if p: "p\<in>S" for p
   using bspec[OF bound p] by (simp only: castm castp[OF p]; simp add: algebra_simps)
 have yl: "y b<m" using lower by arith
 have equality: "w b-delta* of_nat(y b)=V-delta* of_nat m"
   using tie by (simp only: castm castp[OF b]; simp add: algebra_simps)
 show ?thesis using positive answer b yl equality by blast
qed

lemma leadingFace_exists_first_downward_tilt:
 fixes P::"complex poly_operator" and rho sigma::int
 assumes rho: "0<rho" and a: "a\<in>biv_support(leading_form rho sigma P)"
   and first: "\<And>p. p\<in>biv_support(leading_form rho sigma P) \<Longrightarrow> snd a\<le>snd p"
   and below: "\<exists>p\<in>biv_support(pbw_symbol P). snd p<snd a"
 shows "\<exists>t::rat. t< of_int sigma/ of_int rho \<and>
   (\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a) \<and>
   (\<exists>b\<in>biv_support(pbw_symbol P). snd b<snd a \<and> rationalNewtonWeight t b=rationalNewtonWeight t a)"
proof -
 let ?S="biv_support(pbw_symbol P)" let ?t="(of_int sigma/ of_int rho::rat)" let ?w="rationalNewtonWeight ?t"
 have data: "a\<in>?S \<and> (\<forall>p\<in>?S. ?w p\<le>?w a)"
   by (rule iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=rho and sigma=sigma, OF rho] a])
 have top: "?w p\<le>?w a" if "p\<in>?S" for p using data that by blast
 have start: "snd a\<le>snd p" if p: "p\<in>?S" and equal: "?w p=?w a" for p
 proof -
   have bound: "\<forall>b\<in>?S. ?w b\<le>?w p" using top equal by simp
   have face: "p\<in>biv_support(leading_form rho sigma P)"
     by (simp only: leadingForm_mem_iff_rational_slope[OF rho]; rule conjI[OF p bound])
   show ?thesis by (rule first[OF face])
 qed
 obtain delta b where positive: "0<delta"
   and bound: "\<forall>p\<in>?S. ?w p-delta* of_nat(snd p)\<le>?w a-delta* of_nat(snd a)"
   and b: "b\<in>?S" and lower: "snd b<snd a"
   and tie: "?w b-delta* of_nat(snd b)=?w a-delta* of_nat(snd a)"
   using finiteSupport_exists_first_downward_tilt[where S="?S" and y=snd and w="?w"
     and V="?w a" and m="snd a", OF finite_biv_support top start below] by blast
 have shift: "rationalNewtonWeight (?t-delta) p=?w p-delta* of_nat(snd p)" for p
   by (simp add: rationalNewtonWeight_def algebra_simps)
 show ?thesis by (intro exI[of _ "?t-delta"])
   (use positive bound b lower tie in \<open>simp only: shift; auto\<close>)
qed

section \<open>Diagonal Start Adapter\<close>

lemma ggv_preliminary_no_diagonal_leading_top:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and direction: "is_direction rho sigma"
   and d: "d\<in>biv_support(leading_form rho sigma P)"
   and maximal: "\<And>x. x\<in>biv_support(leading_form rho sigma P) \<Longrightarrow> pair_grade x\<le>pair_grade d"
   and diagonal: "fst d=snd d" and positive: "0<fst d"
 shows False
proof -
 obtain F where homogeneous: "weighted_homogeneous rho sigma (rho+sigma) F"
   and companion: "biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P"
   using source pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 have Rhom: "pair_weight rho sigma x=v_degree rho sigma P"
   if "x\<in>biv_support(leading_form rho sigma P)" for x
   using that by (simp add: leading_form_def weighted_component_support)
 have Fhom: "pair_weight rho sigma x=rho+sigma" if "x\<in>biv_support F" for x
   using homogeneous that unfolding weighted_homogeneous_def by blast
 have sum: "rho+sigma\<noteq>0" using direction by (simp add: is_direction_def)
 show False
   by (rule poisson_companion_no_diagonal_homogeneous_max[OF sum Rhom Fhom companion d maximal diagonal positive])
qed

lemma preliminary_horizontal_nonpositive_is_negative:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and nonpositive: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> pair_grade e\<le>0"
   and e: "e\<in>biv_support(leading_form 1 0 P)"
 shows "pair_grade e<0"
proof (rule ccontr)
 assume bad: "\<not>pair_grade e<0"
 have zero: "pair_grade e=0" using bad nonpositive[OF e] by arith
 have diagonal: "fst e=snd e" using zero by (simp add: pair_grade_def)
 have weight: "pair_weight 1 0 e=v_degree 1 0 P"
   using e by (simp add: leading_form_def weighted_component_support)
 have direction: "is_direction 1 0" by (simp add: is_direction_def)
 have degree: "0<v_degree 1 0 P" by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have positive: "0<fst e" using weight degree by (simp add: pair_weight_def)
 have maximal: "pair_grade x\<le>pair_grade e" if "x\<in>biv_support(leading_form 1 0 P)" for x
   using nonpositive[OF that] by (simp only: zero)
 show False
   by (rule ggv_preliminary_no_diagonal_leading_top[OF source pair direction e maximal diagonal positive])
qed

section \<open>Homogeneous Cut Reconstruction\<close>

lemma homogeneous_specialization_coeff_at_support:
 fixes F::"complex bivariate"
 assumes rho: "0<rho" and homogeneous: "weighted_homogeneous rho sigma m F"
   and weight: "pair_weight rho sigma (i,j)=m"
 shows "coeff (map_poly (\<lambda>p. poly p 1) F) j=biv_coeff F i j"
proof -
 have row: "coeff F j=monom (biv_coeff F i j) i"
 proof (rule poly_eqI)
   fix k
   show "coeff (coeff F j) k=coeff (monom (biv_coeff F i j) i) k"
   proof (cases "k=i")
     case True then show ?thesis by (simp add: biv_coeff_def)
   next
     case False
     have zero: "biv_coeff F k j=0"
     proof (rule ccontr)
       assume nonzero: "\<not>biv_coeff F k j=0"
       have member: "(k,j)\<in>biv_support F" using nonzero by (simp add: biv_support_def)
       have other: "pair_weight rho sigma (k,j)=m"
         using homogeneous member unfolding weighted_homogeneous_def by blast
       have product: "rho*int k=rho*int i" using weight other
         by (simp only: pair_weight_def fst_conv snd_conv mult.commute; linarith)
       have "k=i" using product rho by simp
       then show False using False by contradiction
     qed
     show ?thesis using zero False by (simp add: biv_coeff_def)
   qed
 qed
 show ?thesis by (simp add: coeff_map_poly row poly_monom)
qed

lemma homogeneous_eq_of_specialization_eq:
 fixes F G::"complex bivariate"
 assumes rho: "0<rho" and F: "weighted_homogeneous rho sigma m F"
   and G: "weighted_homogeneous rho sigma m G"
   and specialization: "map_poly (\<lambda>p. poly p 1) F=map_poly (\<lambda>p. poly p 1) G"
 shows "F=G"
proof (rule poly_eqI, rule poly_eqI)
 fix j i
 show "coeff (coeff F j) i=coeff (coeff G j) i"
 proof (cases "pair_weight rho sigma (i,j)=m")
   case True
   have Feq: "coeff (map_poly (\<lambda>p. poly p 1) F) j=biv_coeff F i j"
     by (rule homogeneous_specialization_coeff_at_support[OF rho F True])
   have Geq: "coeff (map_poly (\<lambda>p. poly p 1) G) j=biv_coeff G i j"
     by (rule homogeneous_specialization_coeff_at_support[OF rho G True])
   show ?thesis using Feq Geq specialization by (simp add: biv_coeff_def)
 next
   case False
   have zero: "biv_coeff H i j=0" if homogeneous: "weighted_homogeneous rho sigma m H" for H
     using homogeneous False by (auto simp: weighted_homogeneous_def biv_support_def)
   show ?thesis using zero[OF F] zero[OF G] by (simp only: biv_coeff_def)
 qed
qed

lemma diagonal_cut_natDegree_le:
 fixes P::"complex poly_operator"
 assumes degree: "v_degree 1 1 P=int n"
 shows "degree (cut_poly 1 1 P)\<le>n"
proof (rule degree_le, intro allI impI)
 fix j assume above: "n<j"
 have homogeneous: "weighted_homogeneous 1 1 (int n) (leading_form 1 1 P)"
   by (simp only: leading_form_def degree[symmetric]; rule weighted_component_homogeneous)
 have row_zero: "coeff (leading_form 1 1 P) j=0"
 proof (rule poly_eqI)
   fix i
   have impossible: "pair_weight 1 1 (i,j)\<noteq>int n" using above by (simp add: pair_weight_def; arith)
   have zero: "biv_coeff (leading_form 1 1 P) i j=0"
     using homogeneous impossible by (auto simp: weighted_homogeneous_def biv_support_def)
   show "coeff (coeff (leading_form 1 1 P) j) i=coeff 0 i"
     using zero by (simp add: biv_coeff_def)
 qed
 show "coeff (cut_poly 1 1 P) j=0" by (simp add: cut_poly_coeff row_zero)
qed


lemma cut_homogeneous_diff:
 assumes p: "weighted_homogeneous rho sigma m (p::complex bivariate)"
   and q: "weighted_homogeneous rho sigma m q"
 shows "weighted_homogeneous rho sigma m (p-q)"
 using biv_support_diff_subset p q unfolding weighted_homogeneous_def by blast

lemma cut_homogeneous_mult:
 assumes p: "weighted_homogeneous rho sigma m (p::complex bivariate)"
   and q: "weighted_homogeneous rho sigma n q"
 shows "weighted_homogeneous rho sigma (m+n) (p*q)"
 unfolding weighted_homogeneous_def
proof (intro ballI)
 fix u assume member: "u\<in>biv_support(p*q)"
 have pweight: "pair_weight rho sigma v=m" if "v\<in>biv_support p" for v
   using p that unfolding weighted_homogeneous_def by blast
 have qweight: "pair_weight rho sigma v=n" if "v\<in>biv_support q" for v
   using q that unfolding weighted_homogeneous_def by blast
 have upper: "pair_weight rho sigma u\<le>m+n"
   by (rule biv_support_weight_product[OF _ _ member]) (use pweight qweight in auto)
 have opposite: "pair_weight (-rho) (-sigma) v= -pair_weight rho sigma v" for v
   by (simp add: pair_weight_def algebra_simps)
 have lower: "pair_weight (-rho) (-sigma) u\<le> -m+ -n"
   by (rule biv_support_weight_product[OF _ _ member])
      (use pweight qweight in \<open>auto simp: opposite\<close>)
 show "pair_weight rho sigma u=m+n" using upper lower by (simp only: opposite; arith)
qed

lemma cut_homogeneous_power:
 assumes homogeneous: "weighted_homogeneous rho sigma m (p::complex bivariate)"
 shows "weighted_homogeneous rho sigma (int k*m) (p^k)"
proof (induction k)
 case 0
 have support_one: "biv_support(1::complex bivariate)={(0,0)}"
  using weighted_support_monom[where c="1::complex" and a=0 and b=0]
  by (simp add: biv_monom_def monom_0 one_pCons)
 show ?case by (auto simp: weighted_homogeneous_def support_one pair_weight_def)
next
 case (Suc k)
 have product: "weighted_homogeneous rho sigma (m+int k*m) (p*p^k)"
   by (rule cut_homogeneous_mult[OF homogeneous Suc.IH])
 show ?case using product by (simp add: algebra_simps)
qed

lemma cut_diagonal_X_homogeneous:
 "weighted_homogeneous 1 1 1 (biv_monom (1::complex) 1 0)"
 by (simp add: weighted_homogeneous_def weighted_support_monom pair_weight_def)

lemma cut_diagonal_Y_homogeneous:
 "weighted_homogeneous 1 1 1 (biv_monom (1::complex) 0 1)"
 by (simp add: weighted_homogeneous_def weighted_support_monom pair_weight_def)

lemma cut_specialize_hom:
 "coefficient_hom (map_poly (\<lambda>p::complex poly. poly p 1))"
 by (rule coefficient_hom_map_poly[OF coefficient_hom_poly_eval])

lemma diagonal_face_eq_of_factored_cut:
 fixes P::"complex poly_operator" and lam alpha beta::complex
 assumes degree: "v_degree 1 1 P=int(a+u+v)"
   and cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
 shows "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
   (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
proof -
 let ?X="biv_monom (1::complex) 1 0"
 let ?Y="biv_monom (1::complex) 0 1"
 let ?F="[:[:lam:]:]*?X^a*(?Y-[:[:alpha:]:]*?X)^u*(?Y-[:[:beta:]:]*?X)^v"
 have alpha_hom: "weighted_homogeneous 1 1 1 (?Y-[:[:alpha:]:]*?X)"
   by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous
     native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have beta_hom: "weighted_homogeneous 1 1 1 (?Y-[:[:beta:]:]*?X)"
   by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous
     native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have xa: "weighted_homogeneous 1 1 (int a) (?X^a)"
   using cut_homogeneous_power[OF cut_diagonal_X_homogeneous, where k=a] by simp
 have au: "weighted_homogeneous 1 1 (int u) ((?Y-[:[:alpha:]:]*?X)^u)"
   using cut_homogeneous_power[OF alpha_hom, where k=u] by simp
 have bv: "weighted_homogeneous 1 1 (int v) ((?Y-[:[:beta:]:]*?X)^v)"
   using cut_homogeneous_power[OF beta_hom, where k=v] by simp
 have shaped: "weighted_homogeneous 1 1 (int(a+u+v)) ?F"
   using cut_homogeneous_mult[OF cut_homogeneous_mult[OF
     native_homogeneous_scalar_multiple[OF xa] au] bv] by simp
 have face_hom: "weighted_homogeneous 1 1 (int(a+u+v)) (leading_form 1 1 P)"
   unfolding degree[symmetric] leading_form_def by (rule weighted_component_homogeneous)
 have diff: "map_poly (\<lambda>p::complex poly. poly p 1) (A-B)=
   map_poly (\<lambda>p. poly p 1) A-map_poly (\<lambda>p. poly p 1) B" for A B
   by (rule poly_eqI) (simp add: coeff_map_poly poly_diff)
 have multiply: "map_poly (\<lambda>p::complex poly. poly p 1) (A*B)=
   map_poly (\<lambda>p. poly p 1) A*map_poly (\<lambda>p. poly p 1) B" for A B
   using cut_specialize_hom unfolding coefficient_hom_def by blast
 have special: "map_poly (\<lambda>p. poly p 1) ?F=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
   by (simp only: multiply
     coefficient_hom_power[OF cut_specialize_hom] diff)
      (simp add: biv_monom_def map_poly_monom poly_monom map_poly_pCons monom_Suc monom_0 pCons_one)
 show ?thesis by (rule homogeneous_eq_of_specialization_eq[OF _ face_hom shaped])
   (simp, simp only: cut_poly_def[symmetric] special cut)
qed

lemma diagonal_face_eq_of_constant_cut:
 fixes P::"complex poly_operator" and lam::complex
 assumes degree: "v_degree 1 1 P=int n" and cut: "cut_poly 1 1 P=[:lam:]"
 shows "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^n"
 using diagonal_face_eq_of_factored_cut[where P=P and lam=lam and alpha=0 and beta=0
   and a=n and u=0 and v=0] degree cut by simp

lemma counterexample_diagonal_cut_ne_zero:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "cut_poly 1 1 P\<noteq>0"
proof
 assume cut_zero: "cut_poly 1 1 P=0"
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 1 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have face_nonzero: "leading_form 1 1 P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 have homogeneous: "weighted_homogeneous 1 1 (v_degree 1 1 P) (leading_form 1 1 P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have zero_homogeneous: "weighted_homogeneous 1 1 (v_degree 1 1 P) (0::complex bivariate)"
   by (simp add: weighted_homogeneous_def)
 have specialized: "map_poly (\<lambda>p. poly p 1) (leading_form 1 1 P)=
   map_poly (\<lambda>p. poly p 1) (0::complex bivariate)"
   using cut_zero by (simp add: cut_poly_def)
 have "leading_form 1 1 P=0"
   by (rule homogeneous_eq_of_specialization_eq[OF _ homogeneous zero_homogeneous specialized]) simp
 then show False using face_nonzero by contradiction
qed

section \<open>Negative Face Boundaries\<close>

lemma negative_boundary_support_nonempty:
 fixes F::"complex bivariate"
 assumes F: "F\<noteq>0"
 shows "biv_support F\<noteq>{}"
proof
 assume empty: "biv_support F={}"
 have "F=0" by (rule biv_eqI) (use empty in \<open>auto simp: biv_support_def\<close>)
 then show False using F by contradiction
qed

lemma counterexample_last_negative_face_meets_horizontal:
 fixes P Q::"complex poly_operator" and rho s j::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
   and index: "j+1=length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
   and face: "in_direction (int rho) (-int s) P"
 shows "\<exists>a. a\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   a\<in>biv_support(leading_form 1 0 P) \<and>
   (\<forall>p\<in>biv_support(leading_form (int rho) (-int s) P). snd p\<le>snd a)"
proof -
 let ?S="biv_support(leading_form (int rho) (-int s) P)"
 let ?t1="(of_int(-int s)/ of_int(int rho)::rat)"
 have nonempty: "?S\<noteq>{}" using face by (auto simp: in_direction_def)
 have attained: "Max(snd ` ?S)\<in>snd ` ?S" by (rule Max_in) (use nonempty in auto)
 obtain a where a: "a\<in>?S" and ax: "snd a=Max(snd ` ?S)"
 proof (rule imageE[OF attained])
   fix a assume member: "a\<in>?S" and equality: "Max(snd ` ?S)=snd a"
   show thesis by (rule that[OF member equality[symmetric]])
 qed
 have last: "snd p\<le>snd a" if "p\<in>?S" for p unfolding ax by (rule Max_ge) (simp, rule imageI[OF that])
 have horizontal: "is_direction 1 0" by (simp add: is_direction_def)
 have degree: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair horizontal])
 have nz: "leading_form 1 0 P\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF degree])
 obtain b where b: "b\<in>biv_support(leading_form 1 0 P)"
   using negative_boundary_support_nonempty[OF nz] by blast
 have rho_int: "0<int rho" using rho by simp
 have slope: "?t1<(of_int(0::int)/ of_int(1::int)::rat)" using rho s by simp
 have order: "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
   by (rule leadingFace_points_ordered_by_rational_slope[OF rho_int zero_less_one slope a b])
 have ahorizontal: "a\<in>biv_support(leading_form 1 0 P)"
 proof (cases "snd a<snd b")
   case False
   have "a=b" using order False by auto
   then show ?thesis using b by simp
 next
   case True
   have araw: "a\<in>biv_support(pbw_symbol P)" using a
     by (simp add: leading_form_def weighted_component_support)
   have braw: "b\<in>biv_support(pbw_symbol P)" and bmax:
     "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 p\<le>rationalNewtonWeight 0 b"
     using b by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp)+
   have above: "\<exists>p\<in>biv_support(pbw_symbol P). snd a<snd p" using braw True by blast
   obtain t c where after: "?t1<t"
     and maximal: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a"
     and c: "c\<in>biv_support(pbw_symbol P)" and higher: "snd a<snd c"
     and tie: "rationalNewtonWeight t c=rationalNewtonWeight t a"
     using leadingFace_exists_first_upward_tilt[OF rho_int a last above] by blast
   have before: "t\<le>0"
   proof (rule ccontr)
     assume "\<not>t\<le>0" then have positive: "0<t" by arith
     have later: "rationalNewtonWeight 0 a\<le>rationalNewtonWeight 0 b" using bmax araw by blast
     have first: "rationalNewtonWeight t b\<le>rationalNewtonWeight t a" using maximal braw by blast
     have product: "0<t*(of_nat(snd b)- of_nat(snd a))"
       by (rule mult_pos_pos) (use positive True in auto)
     show False using first later product
       by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
   qed
   have valid: "j<length(ggv_ordered_negative_face_slopes P)" using index by arith
   have member: "ggv_ordered_negative_face_slopes P!j\<in>set(ggv_ordered_negative_face_slopes P)"
     by (rule nth_mem[OF valid])
   have left: "-1<?t1" using ggv_ordered_negative_slope_bounds[OF member]
     by (simp only: entry; blast)
   have zero: "t=0"
   proof (rule ccontr)
     assume "t\<noteq>0"
     then have right: "t<0" using before by arith
     have lt: "-1<t" using left after by arith
     have distinct: "a\<noteq>c" using higher by auto
     have entry_t: "t\<in>set(ggv_ordered_negative_face_slopes P)"
       using rationalSlope_two_maximizers_mem_ordered_negative_slopes[OF lt right araw c _ tie distinct] maximal
         by blast
     have "t\<le>ggv_ordered_negative_face_slopes P!j"
       by (rule sortedLT_mem_le_last[OF ggv_ordered_negative_slopes_strict index entry_t])
     then show False using after by (simp only: entry; arith)
   qed
   show ?thesis
     by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp only: of_int_0
         of_int_1 div_0; rule conjI[OF araw]; use maximal zero in blast)
 qed
 show ?thesis using a ahorizontal last by blast
qed

lemma first_negative_face_meets_diagonal:
 fixes P::"complex poly_operator" and rho s::nat
 assumes rho: "0<rho" and s: "0<s"
   and nonempty: "0<length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!0=(of_int(-int s)/ of_int(int rho)::rat)"
   and face: "in_direction (int rho) (-int s) P"
   and b: "b\<in>biv_support(leading_form 1 (-1) P)"
 shows "\<exists>a. a\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   a\<in>biv_support(leading_form 1 (-1) P) \<and>
   (\<forall>p\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd p)"
proof -
 let ?S="biv_support(leading_form (int rho) (-int s) P)" let ?t1="(of_int(-int s)/ of_int(int rho)::rat)"
 have Sne: "?S\<noteq>{}" using face by (auto simp: in_direction_def)
 have attained: "Min(snd ` ?S)\<in>snd ` ?S" by (rule Min_in) (use Sne in auto)
 obtain a where a: "a\<in>?S" and ax: "snd a=Min(snd ` ?S)"
 proof (rule imageE[OF attained])
   fix a assume member: "a\<in>?S" and equality: "Min(snd ` ?S)=snd a"
   show thesis by (rule that[OF member equality[symmetric]])
 qed
 have first: "snd a\<le>snd p" if "p\<in>?S" for p unfolding ax
   by (rule Min_le) (simp, rule imageI[OF that])
 have member: "ggv_ordered_negative_face_slopes P!0\<in>set(ggv_ordered_negative_face_slopes P)"
   by (rule nth_mem[OF nonempty])
 have left: "-1<?t1" and right: "?t1<0"
   using ggv_ordered_negative_slope_bounds[OF member] by (simp only: entry; blast)+
 have rho_int: "0<int rho" using rho by simp
 have slope: "(of_int(-1::int)/ of_int(1::int)::rat)<?t1" using left by simp
 have order: "snd b\<le>snd a \<and> (snd b=snd a \<longrightarrow> b=a)"
   by (rule leadingFace_points_ordered_by_rational_slope[OF zero_less_one rho_int slope b a])
 have adiagonal: "a\<in>biv_support(leading_form 1 (-1) P)"
 proof (cases "snd b<snd a")
   case False
   have "b=a" using order False by auto
   then show ?thesis using b by simp
 next
   case True
   have araw: "a\<in>biv_support(pbw_symbol P)" using a
     by (simp add: leading_form_def weighted_component_support)
   have braw: "b\<in>biv_support(pbw_symbol P)" and bmax:
     "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight (-1) p\<le>rationalNewtonWeight (-1) b"
     using b by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp)+
   have below: "\<exists>p\<in>biv_support(pbw_symbol P). snd p<snd a" using braw True by blast
   obtain t c where before: "t<?t1"
     and maximal: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a"
     and c: "c\<in>biv_support(pbw_symbol P)" and lower: "snd c<snd a"
     and tie: "rationalNewtonWeight t c=rationalNewtonWeight t a"
     using leadingFace_exists_first_downward_tilt[OF rho_int a first below] by blast
   have after: "-1\<le>t"
   proof (rule ccontr)
     assume "\<not>-1\<le>t" then have less: "t< -1" by arith
     have diagonal: "rationalNewtonWeight (-1) a\<le>rationalNewtonWeight (-1) b"
       using bmax araw by blast
     have first_bound: "rationalNewtonWeight t b\<le>rationalNewtonWeight t a"
       using maximal braw by blast
     have product: "0<(-1-t)*(of_nat(snd a)- of_nat(snd b))"
       by (rule mult_pos_pos) (use less True in auto)
     show False using first_bound diagonal product
       by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
   qed
   have equal: "t= -1"
   proof (rule ccontr)
     assume "t\<noteq> -1"
     then have lt: "-1<t" using after by arith
     have rt: "t<0" using before right by arith
     have distinct: "a\<noteq>c" using lower by auto
     have entry_t: "t\<in>set(ggv_ordered_negative_face_slopes P)"
       using rationalSlope_two_maximizers_mem_ordered_negative_slopes[OF lt rt araw c _ tie distinct] maximal
         by blast
     have "ggv_ordered_negative_face_slopes P!0\<le>t"
       by (rule sortedLT_first_le_mem[OF ggv_ordered_negative_slopes_strict nonempty entry_t])
     then show False using before by (simp only: entry; arith)
   qed
   show ?thesis
     by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp only: of_int_1
         of_int_minus div_by_1; rule conjI[OF araw]; use maximal equal in blast)
 qed
 show ?thesis using a adiagonal first by blast
qed

end
