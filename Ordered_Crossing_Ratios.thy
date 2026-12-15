theory Ordered_Crossing_Ratios
  imports GGV_Companion_Theory Face_Slope_Geometry Small_Degree_Tables
    Companion_Endpoint_Geometry Negative_Face_Adjacency
begin

text \<open>Normalized companion endpoints, negative face grades, subrectangular case support,
ordered crossing selection, and global paired weight ratios.\<close>

section \<open>Normalized Companion Endpoints\<close>

lemma companion_support_recovers_primitive_direction:
 fixes F::"complex bivariate" and rho s f1 f2::nat and degree::int
 assumes direction: "is_direction(int rho)(-int s)" and f1: "2\<le>f1"
   and homogeneous: "weighted_homogeneous(int rho)(-int s) degree F"
   and base: "(1,1)\<in>biv_support F" and endpt: "(f1,f2)\<in>biv_support F"
 shows "rho=(f2-1) div gcd(f1-1)(f2-1) \<and> s=(f1-1) div gcd(f1-1)(f2-1)"
proof -
 have rho: "0<rho" using direction by (simp add: is_direction_def; arith)
 have primitive: "coprime rho s" using direction
   by (simp add: is_direction_def coprime_iff_gcd_eq_1)
 have bw: "pair_weight(int rho)(-int s)(1,1)=degree" and ew:
   "pair_weight(int rho)(-int s)(f1,f2)=degree"
   using homogeneous base endpt unfolding weighted_homogeneous_def by blast+
 have weights: "int rho*int f1-int s*int f2=int rho-int s"
   using bw ew by (simp add: pair_weight_def mult.commute)
 have f2: "1\<le>f2"
 proof (rule ccontr)
   assume "\<not>1\<le>f2"
   then have zero: "f2=0" by arith
   have product: "0<int rho*(int f1-1)" using rho f1 by (intro mult_pos_pos) simp_all
   show False using weights product by (simp add: zero algebra_simps; linarith)
 qed
 have signed: "int(rho*(f1-1))=int(s*(f2-1))"
   using weights f1 f2 by (simp add: of_nat_diff algebra_simps; linarith)
 have line: "rho*(f1-1)=s*(f2-1)" using signed by (simp only: of_nat_eq_iff)
 have first_positive: "0<f1-1" using f1 by arith
 show ?thesis by (rule primitive_direction_of_weight_line[OF rho first_positive primitive line])
qed

lemma homogeneous_small_degree_forbidden_corner:
 fixes R F::"complex bivariate" and rho s u v r t f1 f2::nat and degree degreeF::int
 assumes Rhom: "weighted_homogeneous(int rho)(-int s) degree R"
   and Fhom: "weighted_homogeneous(int rho)(-int s) degreeF F"
   and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
   and base: "(1,1)\<in>biv_support F" and Fend: "(f1,f2)\<in>biv_support F"
   and crossing: "u<v" and small: "u+v\<le>15" and f1: "2\<le>f1" and proportional: "f1*v=f2*u"
   and start_positive: "t<r" and predecessor: "r<u" and direction: "is_direction(int rho)(-int s)"
 shows "let d=gcd(f1-1)(f2-1); rho'=(f2-1) div d; s'=(f1-1) div d in
 d=1 \<and> 0<rho' \<and> (\<exists>h::nat. 2\<le>h \<and> t\<le>h \<and> v=t+rho'*h \<and> rho'*r+(h-t)*s'=rho'*h-1)"
proof -
 have normalized: "rho=(f2-1) div gcd(f1-1)(f2-1) \<and> s=(f1-1) div gcd(f1-1)(f2-1)"
   by (rule companion_support_recovers_primitive_direction[OF direction f1 Fhom base Fend])
 have homogeneous: "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight(int rho)(-int s) e=degree"
   using Rhom unfolding weighted_homogeneous_def by blast
 have line: "rho*u+s*t=rho*r+s*v"
   by (rule homogeneous_endpoints_weight_equation[OF homogeneous endpt start])
 have normalized_line: "let d=gcd(f1-1)(f2-1); rho'=(f2-1) div d; s'=(f1-1) div d in
   rho'*u+s'*t=rho'*r+s'*v" using normalized line by simp
 show ?thesis
   by (rule ggv_small_degree_coordinates_forbidden_corner[OF crossing small f1 proportional start_positive predecessor normalized_line])
qed

lemma counterexample_crossing_root_companion_endpoint:
 fixes P Q::"complex poly_operator" and R::"complex bivariate" and nu::complex
   and rho s m u v r t::nat and w::int
 assumes pair: "is_counterexample_pair P Q" and s: "0<s" and m: "0<m"
   and direction: "is_direction(int rho)(-int s)" and R: "R\<noteq>0" and nu: "nu\<noteq>0"
   and homogeneous: "weighted_homogeneous(int rho)(-int s) w R"
   and face: "leading_form(int rho)(-int s) P=[:[:nu:]:]*R^m"
   and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
   and max: "\<And>e. e\<in>biv_support R \<Longrightarrow> fst e\<le>u"
   and start_positive: "t<r" and end_negative: "u<v"
 shows "\<exists>F::complex bivariate. \<exists>f1 f2::nat.
 weighted_homogeneous(int rho)(-int s)(int rho-int s) F \<and>
 biv_poisson R F=R \<and> (1,1)\<in>biv_support F \<and> 1<card(biv_support F) \<and>
 (f1,f2)\<in>biv_support F \<and> (\<forall>e\<in>biv_support F. fst e\<le>f1) \<and>
 2\<le>f1 \<and> f1*v=f2*u \<and>
 rho=(f2-1) div gcd(f1-1)(f2-1) \<and> s=(f1-1) div gcd(f1-1)(f2-1)"
proof -
 have source: "GGVPreliminaryCompanionInput"
   by (rule preliminary_companion_from_actual_GGV_companion)
 have all_pairs: "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
   (\<forall>rho sigma. is_direction rho sigma \<longrightarrow>
    (\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and>
      biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P))"
   using source unfolding GGVPreliminaryCompanionInput_def .
 have available: "is_counterexample_pair P Q \<longrightarrow>
   (\<forall>rho sigma. is_direction rho sigma \<longrightarrow>
    (\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and>
      biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P))"
   by (rule spec[OF spec[OF all_pairs, of P], of Q])
 have directions: "\<forall>rho sigma. is_direction rho sigma \<longrightarrow>
    (\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and>
      biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P)"
   by (rule mp[OF available pair])
 have at_direction: "\<exists>F. weighted_homogeneous (int rho) (-int s) (int rho-int s) F \<and>
    biv_poisson (leading_form (int rho) (-int s) P) F=leading_form (int rho) (-int s) P"
   using mp[OF spec[OF spec[OF directions, of "int rho"], of "-int s"] direction]
   by (simp only: diff_conv_add_uminus)
 obtain F0 where F0hom: "weighted_homogeneous(int rho)(-int s)(int rho-int s) F0"
   and F0br: "biv_poisson ([:[:nu:]:]*R^m) F0=[:[:nu:]:]*R^m"
   using at_direction by (simp only: face; blast)
 let ?F="[:[:of_nat m:]:]*F0"
 have Fhom: "weighted_homogeneous(int rho)(-int s)(int rho-int s) ?F"
   by (rule native_homogeneous_scalar_multiple[OF F0hom])
 have companion: "biv_poisson R ?F=R" by (rule poisson_power_companion_cancel[OF nu m R F0br])
 have slope: "s<rho" using direction by (simp add: is_direction_def; arith)
 have Fpointwise: "\<And>e. e\<in>biv_support ?F \<Longrightarrow> pair_weight(int rho)(-int s) e=int rho-int s"
   using Fhom unfolding weighted_homogeneous_def by blast
 have Rpointwise: "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight(int rho)(-int s) e=w"
   using homogeneous unfolding weighted_homogeneous_def by blast
 have base: "(1,1)\<in>biv_support ?F"
   by (rule homogeneous_companion_base_mem[OF s slope R Fpointwise companion])
 have positive: "0<pair_grade(r,t)" and negative: "pair_grade(u,v)<0"
   using start_positive end_negative by (simp_all add: pair_grade_def)
 have nonmonomial: "1<card(biv_support ?F)"
   by (rule crossing_poisson_companion_nonmonomial[OF base companion start endpt positive negative])
 have nonempty: "biv_support ?F\<noteq>{}" using base by blast
 have attained: "Max(fst ` biv_support ?F)\<in>fst ` biv_support ?F"
   by (rule Max_in) (use nonempty in auto)
 obtain f1 f2 where Fend: "(f1,f2)\<in>biv_support ?F" and xmax: "f1=Max(fst ` biv_support ?F)"
   using attained by (auto simp: image_iff)
 have Fmax: "fst e\<le>f1" if "e\<in>biv_support ?F" for e
   unfolding xmax by (rule Max_ge) (simp, rule imageI[OF that])
 have first: "2\<le>f1"
   by (rule homogeneous_companion_end_x_ge_two[OF s direction Fpointwise base Fmax nonmonomial])
 have endpoint_proportional: "f1*v=f2*u"
   by (rule homogeneous_companion_end_proportional[OF s first Rpointwise Fpointwise endpt Fend max Fmax companion])
 have normalized: "rho=(f2-1) div gcd(f1-1)(f2-1) \<and> s=(f1-1) div gcd(f1-1)(f2-1)"
   by (rule companion_support_recovers_primitive_direction[OF direction first Fhom base Fend])
 show ?thesis
   using Fhom companion base nonmonomial Fend Fmax first endpoint_proportional normalized by blast
qed

lemma counterexample_crossing_root_small_degree_coordinates:
 fixes P Q::"complex poly_operator" and R::"complex bivariate" and nu::complex
   and rho s m u v r t::nat and w::int
 assumes pair: "is_counterexample_pair P Q" and s: "0<s" and m: "0<m"
   and direction: "is_direction(int rho)(-int s)" and R: "R\<noteq>0" and nu: "nu\<noteq>0"
   and homogeneous: "weighted_homogeneous(int rho)(-int s) w R"
   and face: "leading_form(int rho)(-int s) P=[:[:nu:]:]*R^m"
   and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
   and max: "\<And>e. e\<in>biv_support R \<Longrightarrow> fst e\<le>u"
   and start_positive: "t<r" and end_negative: "u<v" and predecessor: "r<u" and small: "u+v\<le>15"
 shows "\<exists>F::complex bivariate. \<exists>f1 f2 h::nat.
 weighted_homogeneous(int rho)(-int s)(int rho-int s) F \<and>
 biv_poisson R F=R \<and> (1,1)\<in>biv_support F \<and>
 (f1,f2)\<in>biv_support F \<and> (\<forall>e\<in>biv_support F. fst e\<le>f1) \<and>
 2\<le>f1 \<and> f1*v=f2*u \<and> gcd(f1-1)(f2-1)=1 \<and>
 2\<le>h \<and> t\<le>h \<and> v=t+rho*h \<and> rho*r+(h-t)*s=rho*h-1"
proof -
 obtain F f1 f2 where Fhom: "weighted_homogeneous(int rho)(-int s)(int rho-int s) F"
   and companion: "biv_poisson R F=R" and base: "(1,1)\<in>biv_support F"
   and Fend: "(f1,f2)\<in>biv_support F" and Fmax: "\<forall>e\<in>biv_support F. fst e\<le>f1"
   and first: "2\<le>f1" and endpoint_proportional: "f1*v=f2*u"
   and normalized: "rho=(f2-1) div gcd(f1-1)(f2-1) \<and> s=(f1-1) div gcd(f1-1)(f2-1)"
   using counterexample_crossing_root_companion_endpoint[OF pair s m direction R nu homogeneous face endpt start max start_positive end_negative]
     by blast
 have corner: "gcd(f1-1)(f2-1)=1 \<and> (\<exists>h::nat. 2\<le>h \<and> t\<le>h \<and> v=t+rho*h \<and> rho*r+(h-t)*s=rho*h-1)"
   using homogeneous_small_degree_forbidden_corner[OF homogeneous Fhom endpt start base Fend end_negative small first endpoint_proportional start_positive predecessor direction]
   by (simp only: Let_def normalized[THEN conjunct1, symmetric]
       normalized[THEN conjunct2, symmetric]; blast)
 have gcd_one: "gcd(f1-1)(f2-1)=1" by (rule conjunct1[OF corner])
 obtain h where h: "2\<le>h" "t\<le>h" "v=t+rho*h" "rho*r+(h-t)*s=rho*h-1"
   using conjunct2[OF corner] by blast
 show ?thesis
   by (rule exI[where x=F], rule exI[where x=f1], rule exI[where x=f2], rule exI[where x=h])
      (intro conjI Fhom companion base Fend Fmax first endpoint_proportional gcd_one h)
qed

section \<open>Negative Face Grade\<close>

lemma negative_face_min_y_max_grade:
 fixes P::"complex poly_operator" and rho s::nat
 assumes rho: "0<rho" and s: "0<s" and sum: "s<rho"
   and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and minimum: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd a\<le>snd e"
 shows "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). pair_grade e\<le>pair_grade a"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(leading_form (int rho) (-int s) P)"
 have weight: "pair_weight (int rho) (-int s) e=pair_weight (int rho) (-int s) a"
   using e a by (simp add: leading_form_def weighted_component_support)
 have product: "0\<le>(int rho-int s)*(int(snd e)-int(snd a))"
   by (rule mult_nonneg_nonneg) (use sum minimum[OF e] in auto)
 have scaled: "int rho*(pair_grade e-pair_grade a)= -(int rho-int s)*(int(snd e)-int(snd a))"
   using weight by (simp add: pair_grade_def pair_weight_def algebra_simps)
 have bound: "int rho*pair_grade e\<le>int rho*pair_grade a"
   using scaled product by (simp add: algebra_simps; linarith)
 have positive: "0<int rho" using rho by simp
 show "pair_grade e\<le>pair_grade a" using bound by (simp only: mult_le_cancel_left_pos[OF positive])
qed

lemma ggv_preliminary_negative_face_min_y_grade_ne_zero:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rho: "0<rho" and s: "0<s" and direction: "is_direction (int rho) (-int s)"
   and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and minimum: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd a\<le>snd e"
 shows "pair_grade a\<noteq>0"
proof
 assume zero: "pair_grade a=0"
 have sum: "s<rho" using direction by (simp add: is_direction_def; arith)
 have diagonal: "fst a=snd a" using zero by (simp add: pair_grade_def)
 have degree: "0<v_degree (int rho) (-int s) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have weight: "pair_weight (int rho) (-int s) a=v_degree (int rho) (-int s) P"
   using a by (simp add: leading_form_def weighted_component_support)
 have positive: "0<fst a"
 proof (rule ccontr)
   assume "\<not>0<fst a" then have x: "fst a=0" by arith
   have y: "snd a=0" using diagonal x by simp
   show False using weight degree by (simp add: pair_weight_def x y)
 qed
 have maximal: "pair_grade e\<le>pair_grade a"
   if "e\<in>biv_support(leading_form (int rho) (-int s) P)" for e
   using negative_face_min_y_max_grade[OF rho s sum a minimum] that by blast
 show False
   by (rule ggv_preliminary_no_diagonal_leading_top[OF source pair direction a maximal diagonal positive])
qed

section \<open>Paired Endpoint Weight Ratios\<close>

lemma leadingFace_max_y_eq_max_x:
 fixes P::"complex poly_operator" and rho s::nat
 assumes rho: "0<rho" and s: "0<s"
   and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and b: "b\<in>biv_support(leading_form (int rho) (-int s) P)"
   and ay: "snd b\<le>snd a" and bx: "fst a\<le>fst b"
 shows "a=b"
proof -
 have aw: "pair_weight (int rho) (-int s) a=v_degree (int rho) (-int s) P"
   and bw: "pair_weight (int rho) (-int s) b=v_degree (int rho) (-int s) P"
   using a b by (simp_all add: leading_form_def weighted_component_support)
 have equation: "int rho*(int(fst b)-int(fst a))+int s*(int(snd a)-int(snd b))=0"
   using aw bw by (simp add: pair_weight_def algebra_simps; linarith)
 have xp: "0\<le>int rho*(int(fst b)-int(fst a))" using bx by (intro mult_nonneg_nonneg) simp_all
 have yp: "0\<le>int s*(int(snd a)-int(snd b))" using ay by (intro mult_nonneg_nonneg) simp_all
 have xzero: "int rho*(int(fst b)-int(fst a))=0" using equation xp yp by linarith
 have yzero: "int s*(int(snd a)-int(snd b))=0" using equation xp yp by linarith
 have x: "fst a=fst b" using xzero rho by auto
 have y: "snd a=snd b" using yzero s by auto
 show ?thesis using x y by (simp add: prod_eq_iff)
qed

lemma counterexample_negative_face_maxima_proportional:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
   and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and b: "b\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and amax: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd e\<le>snd a"
   and bmax: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) Q) \<Longrightarrow> snd e\<le>snd b"
 shows "\<exists>n d::nat. 0<n \<and> 0<d \<and> coprime d n \<and> n*fst a=d*fst b \<and> n*snd a=d*snd b"
proof -
 obtain n d u v r t where n: "0<n" and d: "0<d" and cop: "coprime d n"
   and Pend: "(d*u,d*v)\<in>biv_support(leading_form (int rho) (-int s) P)"
   and Qend: "(n*u,n*v)\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and Pbound: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). d*r\<le>fst e \<and> fst e\<le>d*u"
   and Qbound: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) Q). n*r\<le>fst e \<and> fst e\<le>n*u"
   using counterexample_strict_negative_face_proportional_endpoints[OF pair s direction] by blast
 have ay: "snd(d*u,d*v)\<le>snd a" by (rule amax[OF Pend])
 have ax: "fst a\<le>fst(d*u,d*v)" using Pbound a by auto
 have ae: "a=(d*u,d*v)" by (rule leadingFace_max_y_eq_max_x[OF rho s a Pend ay ax])
 have b_y: "snd(n*u,n*v)\<le>snd b" by (rule bmax[OF Qend])
 have bx: "fst b\<le>fst(n*u,n*v)" using Qbound b by auto
 have be: "b=(n*u,n*v)" by (rule leadingFace_max_y_eq_max_x[OF rho s b Qend b_y bx])
 show ?thesis by (intro exI[of _ n] exI[of _ d])
   (use n d cop in \<open>simp add: ae be mult.assoc mult.commute mult.left_commute\<close>)
qed

lemma paired_face_points_common_weight_ratio:
 fixes P Q::"complex poly_operator" and n d::nat
   and rho1 sigma1 rho2 sigma2::int and a b::"nat \<times> nat"
 assumes a1: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and a2: "a\<in>biv_support(leading_form rho2 sigma2 P)"
   and b1: "b\<in>biv_support(leading_form rho1 sigma1 Q)"
   and b2: "b\<in>biv_support(leading_form rho2 sigma2 Q)"
   and x: "n*fst a=d*fst b" and y: "n*snd a=d*snd b"
 shows "v_degree rho1 sigma1 P*int n=v_degree rho1 sigma1 Q*int d \<and>
   v_degree rho2 sigma2 P*int n=v_degree rho2 sigma2 Q*int d"
proof -
 have aweight: "pair_weight rho sigma a=v_degree rho sigma P"
   if "a\<in>biv_support(leading_form rho sigma P)" for rho sigma
   using that by (simp add: leading_form_def weighted_component_support)
 have bweight: "pair_weight rho sigma b=v_degree rho sigma Q"
   if "b\<in>biv_support(leading_form rho sigma Q)" for rho sigma
   using that by (simp add: leading_form_def weighted_component_support)
 have xi: "int n*int(fst a)=int d*int(fst b)" using x
   by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
 have yi: "int n*int(snd a)=int d*int(snd b)" using y
   by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
 have proportional: "pair_weight rho sigma a*int n=pair_weight rho sigma b*int d" for rho sigma
 proof -
   have "pair_weight rho sigma a*int n = rho*(int n*int(fst a))+sigma*(int n*int(snd a))"
     by (simp add: pair_weight_def algebra_simps)
   also have "...=rho*(int d*int(fst b))+sigma*(int d*int(snd b))" by (simp only: xi yi)
   also have "...=pair_weight rho sigma b*int d" by (simp add: pair_weight_def algebra_simps)
   finally show ?thesis .
 qed
 show ?thesis using proportional[of rho1 sigma1] proportional[of rho2 sigma2]
   by (simp only: aweight[OF a1] aweight[OF a2] bweight[OF b1] bweight[OF b2])
qed

lemma counterexample_paired_last_negative_meets_horizontal:
 fixes P Q::"complex poly_operator" and rho s j::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
   and index: "j+1=length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
   and face: "in_direction (int rho) (-int s) P"
 shows "\<exists>a b. \<exists>n d::nat.
 a\<in>biv_support(leading_form (int rho) (-int s) P) \<and> a\<in>biv_support(leading_form 1 0 P) \<and>
 b\<in>biv_support(leading_form (int rho) (-int s) Q) \<and> b\<in>biv_support(leading_form 1 0 Q) \<and>
 0<n \<and> 0<d \<and> coprime d n \<and> n*fst a=d*fst b \<and> n*snd a=d*snd b"
proof -
 obtain a where aN: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and aH: "a\<in>biv_support(leading_form 1 0 P)"
   and amax: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd e\<le>snd a"
   using counterexample_last_negative_face_meets_horizontal[OF pair rho s direction index entry face]
     by blast
 have negative: "-int s<0" using s by simp
 have faceQ: "in_direction (int rho) (-int s) Q"
   using counterexample_strict_negative_InDir_iff[OF pair direction negative] face by blast
 have lists: "ggv_ordered_negative_face_slopes P=ggv_ordered_negative_face_slopes Q"
   by (rule ggv_ordered_negative_slopes_eq[OF pair])
 have indexQ: "j+1=length(ggv_ordered_negative_face_slopes Q)" using index by (simp only: lists)
 have entryQ: "ggv_ordered_negative_face_slopes Q!j=(of_int(-int s)/ of_int(int rho)::rat)"
   using entry by (simp only: lists)
 obtain b where bN: "b\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and bH: "b\<in>biv_support(leading_form 1 0 Q)"
   and bmax: "\<And>e. e\<in>biv_support(leading_form (int rho) (-int s) Q) \<Longrightarrow> snd e\<le>snd b"
   using counterexample_last_negative_face_meets_horizontal[OF isCounterexamplePair_swap_neg[OF pair] rho s direction indexQ entryQ faceQ]
     by blast
 obtain n d where n: "0<n" and d: "0<d" and cop: "coprime d n" and x: "n*fst a=d*fst b" and y: "n*snd a=d*snd b"
   using counterexample_negative_face_maxima_proportional[OF pair rho s direction aN bN amax bmax]
     by blast
 show ?thesis using aN aH bN bH n d cop x y by blast
qed

lemma counterexample_last_negative_horizontal_common_weight_ratio:
 fixes P Q::"complex poly_operator" and rho s j::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
   and index: "j+1=length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
   and face: "in_direction (int rho) (-int s) P"
 shows "\<exists>n d::nat. 0<n \<and> 0<d \<and> coprime d n \<and>
 v_degree (int rho) (-int s) P*int n=v_degree (int rho) (-int s) Q*int d \<and>
 v_degree 1 0 P*int n=v_degree 1 0 Q*int d"
proof -
 obtain a b n d where aN: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and aH: "a\<in>biv_support(leading_form 1 0 P)"
   and bN: "b\<in>biv_support(leading_form (int rho) (-int s) Q)"
   and bH: "b\<in>biv_support(leading_form 1 0 Q)"
   and n: "0<n" and d: "0<d" and cop: "coprime d n"
   and x: "n*fst a=d*fst b" and y: "n*snd a=d*snd b"
   using counterexample_paired_last_negative_meets_horizontal[OF pair rho s direction index entry face]
     by blast
 have weights: "v_degree (int rho) (-int s) P*int n=v_degree (int rho) (-int s) Q*int d \<and>
   v_degree 1 0 P*int n=v_degree 1 0 Q*int d"
   by (rule paired_face_points_common_weight_ratio[
     where P=P and Q=Q and a=a and b=b and n=n and d=d,
     OF aN aH bN bH x y])
 show ?thesis by (rule exI[where x=n], rule exI[where x=d])
   (intro conjI n d cop conjunct1[OF weights] conjunct2[OF weights])
qed

section \<open>Subrectangular Case Support\<close>

definition is_subrectangular_at::"complex poly_operator \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
 "is_subrectangular_at P a b \<longleftrightarrow> (a,b)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a \<and> snd e\<le>b)"

lemma support_second_coord_le_of_diagonal_grade_bound:
 assumes total: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e+snd e\<le>a+b"
   and grade: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> int a-int b\<le>pair_grade e"
   and e: "e\<in>biv_support(pbw_symbol P)"
 shows "snd e\<le>b"
proof -
 have t: "int(fst e)+int(snd e)\<le>int a+int b" using total[OF e] by simp
 have g: "int a-int b\<le>int(fst e)-int(snd e)" using grade[OF e] by (simp only: pair_grade_def)
 have "int(snd e)\<le>int b" using t g by arith
 then show ?thesis by simp
qed

lemma subrectangular_v_degree:
 assumes rectangle: "is_subrectangular_at P a b"
 shows "v_degree 1 1 P=int(a+b) \<and> v_degree 1 0 P=int a"
proof -
 let ?S="biv_support(pbw_symbol P)"
 have occupied: "(a,b)\<in>?S" and bound: "\<And>e. e\<in>?S \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
   using rectangle unfolding is_subrectangular_at_def by blast+
 have nonempty: "?S\<noteq>{}" using occupied by blast
 have diagonal_bound: "pair_weight 1 1 e\<le>int(a+b)" if "e\<in>?S" for e
   using bound[OF that] by (simp add: pair_weight_def)
 have diagonal_member: "int(a+b)\<in>pair_weight 1 1 ` ?S"
   using imageI[OF occupied, where f="pair_weight 1 1"] by (simp add: pair_weight_def)
 have diagonal_max: "Max(pair_weight 1 1 ` ?S)=int(a+b)"
   proof (rule Max_eqI)
  show "finite(pair_weight 1 1 ` ?S)" by simp
  show "\<And>y. y\<in>pair_weight 1 1 ` ?S \<Longrightarrow> y\<le>int(a+b)"
   using diagonal_bound by auto
  show "int(a+b)\<in>pair_weight 1 1 ` ?S" by (rule diagonal_member)
 qed
 have horizontal_bound: "pair_weight 1 0 e\<le>int a" if "e\<in>?S" for e
   using bound[OF that] by (simp add: pair_weight_def)
 have horizontal_member: "int a\<in>pair_weight 1 0 ` ?S"
   using imageI[OF occupied, where f="pair_weight 1 0"] by (simp add: pair_weight_def)
 have horizontal_max: "Max(pair_weight 1 0 ` ?S)=int a"
   proof (rule Max_eqI)
  show "finite(pair_weight 1 0 ` ?S)" by simp
  show "\<And>y. y\<in>pair_weight 1 0 ` ?S \<Longrightarrow> y\<le>int a"
   using horizontal_bound by auto
  show "int a\<in>pair_weight 1 0 ` ?S" by (rule horizontal_member)
 qed
 show ?thesis using nonempty diagonal_max horizontal_max
   by (simp add: v_degree_def weighted_degree_def)
qed

lemma subrectangular_diagonal_face_unique:
 assumes rectangle: "is_subrectangular_at P a b"
 shows "(a,b)\<in>biv_support(leading_form 1 1 P) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 1 P). e=(a,b))"
proof -
 have occupied: "(a,b)\<in>biv_support(pbw_symbol P)"
   and bounds: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
   using rectangle unfolding is_subrectangular_at_def by blast+
 have degree: "v_degree 1 1 P=int(a+b)" using subrectangular_v_degree[OF rectangle] by blast
 have point: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   using occupied by (simp add: leading_form_def weighted_component_support degree pair_weight_def)
 have unique: "e=(a,b)" if member: "e\<in>biv_support(leading_form 1 1 P)" for e
 proof -
   have raw: "e\<in>biv_support(pbw_symbol P)" and weight: "pair_weight 1 1 e=int(a+b)"
     using member by (auto simp: leading_form_def weighted_component_support degree)
   have sum: "fst e+snd e=a+b" using weight by (simp add: pair_weight_def)
   have first: "fst e=a" and second: "snd e=b" using bounds[OF raw] sum by arith+
   show ?thesis using first second by (simp add: prod_eq_iff)
 qed
 show ?thesis using point unique by blast
qed

lemma subrectangular_corner_mem_horizontal:
 assumes rectangle: "is_subrectangular_at P a b"
 shows "(a,b)\<in>biv_support(leading_form 1 0 P)"
 using rectangle subrectangular_v_degree[OF rectangle]
 by (auto simp: is_subrectangular_at_def leading_form_def weighted_component_support
     pair_weight_def)

lemma counterexample_subrectangular_corner_not_diagonal:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rectangle: "is_subrectangular_at P a b" and positive: "0<a+b"
 shows "a\<noteq>b"
proof
 assume equal: "a=b"
 have apos: "0<a" using positive equal by arith
 have point: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<forall>e\<in>biv_support(leading_form 1 1 P). e=(a,b)"
   using subrectangular_diagonal_face_unique[OF rectangle] by blast+
 have maximal: "pair_grade x\<le>pair_grade(a,b)" if "x\<in>biv_support(leading_form 1 1 P)" for x
   using unique that by auto
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 show False
   by (rule ggv_preliminary_no_diagonal_leading_top[OF source pair direction point maximal])
   (use equal apos in simp_all)
qed

lemma horizontal_min_y_negative_all:
 assumes a: "a\<in>biv_support(leading_form 1 0 P)"
   and min: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> snd a\<le>snd e"
   and negative: "pair_grade a<0" and e: "e\<in>biv_support(leading_form 1 0 P)"
 shows "pair_grade e<0"
proof -
 have aw: "pair_weight 1 0 a=v_degree 1 0 P" and ew: "pair_weight 1 0 e=v_degree 1 0 P"
   using a e by (simp_all add: leading_form_def weighted_component_support)
 have x: "fst a=fst e" using aw ew by (simp add: pair_weight_def)
 show ?thesis using negative min[OF e] by (simp add: pair_grade_def x; arith)
qed

lemma leadingFace_same_y_eq:
 assumes rho: "0<rho" and a: "a\<in>biv_support(leading_form rho sigma P)"
   and b: "b\<in>biv_support(leading_form rho sigma P)" and y: "snd a=snd b"
 shows "a=b"
proof -
 have aw: "pair_weight rho sigma a=v_degree rho sigma P"
   and bw: "pair_weight rho sigma b=v_degree rho sigma P"
   using a b by (simp_all add: leading_form_def weighted_component_support)
 have product: "rho*int(fst a)=rho*int(fst b)" using aw bw
   by (simp only: pair_weight_def y mult.commute; linarith)
 have x: "fst a=fst b" using rho product by simp
 show ?thesis using x y by (simp add: prod_eq_iff)
qed

section \<open>Ordered Crossing Selection\<close>

lemma counterexample_diagonal_face_grade_pos:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and a: "a\<in>biv_support(leading_form 1 (-1) P)"
 shows "0<pair_grade a"
proof -
 obtain d where d: "d\<in>biv_support(pbw_symbol P)" and positive: "0<pair_grade d"
   using ggv_grades_opposite_proved pair by blast
 have maximal: "rationalNewtonWeight (-1) d\<le>rationalNewtonWeight (-1) a"
   using a d by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp; blast)
 have cast: "(of_int(pair_grade d)::rat)\<le> of_int(pair_grade a)"
   using maximal by (simp add: pair_grade_def rationalNewtonWeight_def)
 have "pair_grade d\<le>pair_grade a" using cast by (simp only: of_int_le_iff)
 then show ?thesis using positive by arith
qed

lemma counterexample_diagonal_face_occupied:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "\<exists>a\<in>biv_support(leading_form 1 (-1) P). 0<pair_grade a"
proof -
 obtain d where d: "d\<in>biv_support(pbw_symbol P)" and positive: "0<pair_grade d"
   using ggv_grades_opposite_proved pair by blast
 have nonempty: "biv_support(pbw_symbol P)\<noteq>{}" using d by blast
 have attained: "Max(pair_grade ` biv_support(pbw_symbol P))\<in>pair_grade ` biv_support(pbw_symbol P)"
   by (rule Max_in) (use nonempty in auto)
 obtain a where a: "a\<in>biv_support(pbw_symbol P)" and ax: "pair_grade a=Max(pair_grade ` biv_support(pbw_symbol P))"
 proof (rule imageE[OF attained])
   fix a assume member: "a\<in>biv_support(pbw_symbol P)"
     and equality: "Max(pair_grade ` biv_support(pbw_symbol P))=pair_grade a"
   show thesis by (rule that[OF member equality[symmetric]])
 qed
 have top: "pair_grade e\<le>pair_grade a" if "e\<in>biv_support(pbw_symbol P)" for e
   unfolding ax by (rule Max_ge) (simp, rule imageI[OF that])
 have bound: "rationalNewtonWeight (-1) e\<le>rationalNewtonWeight (-1) a"
   if "e\<in>biv_support(pbw_symbol P)" for e
 proof -
   have "(of_int(pair_grade e)::rat)\<le> of_int(pair_grade a)" using top[OF that] by simp
   then show ?thesis by (simp add: pair_grade_def rationalNewtonWeight_def)
 qed
 have face: "a\<in>biv_support(leading_form 1 (-1) P)"
   by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp only: of_int_1
       of_int_minus div_by_1; rule conjI[OF a]; use bound in blast)
 show ?thesis using face counterexample_diagonal_face_grade_pos[OF pair face] by blast
qed

lemma counterexample_negative_face_slopes_nonempty_of_horizontal_terminal:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
   and terminal: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> pair_grade e<0"
 shows "0<length(ggv_ordered_negative_face_slopes P)"
proof -
 obtain c where c: "c\<in>biv_support(leading_form 1 (-1) P)"
   using counterexample_diagonal_face_occupied[OF pair] by blast
 have nonempty: "biv_support(leading_form 1 (-1) P)\<noteq>{}" using c by blast
 have attained:
   "Max(snd ` biv_support(leading_form 1 (-1) P))\<in>snd ` biv_support(leading_form 1 (-1) P)"
   by (rule Max_in) (use nonempty in auto)
 obtain a where a: "a\<in>biv_support(leading_form 1 (-1) P)"
   and ax: "snd a=Max(snd ` biv_support(leading_form 1 (-1) P))"
 proof (rule imageE[OF attained])
   fix a assume member: "a\<in>biv_support(leading_form 1 (-1) P)"
     and equality: "Max(snd ` biv_support(leading_form 1 (-1) P))=snd a"
   show thesis by (rule that[OF member equality[symmetric]])
 qed
 have last: "snd e\<le>snd a" if "e\<in>biv_support(leading_form 1 (-1) P)" for e
   unfolding ax by (rule Max_ge) (simp, rule imageI[OF that])
 have apos: "0<pair_grade a" by (rule counterexample_diagonal_face_grade_pos[OF pair a])
 have horizontal: "is_direction 1 0" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair horizontal])
 have nz: "leading_form 1 0 P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 obtain b where b: "b\<in>biv_support(leading_form 1 0 P)"
   using negative_boundary_support_nonempty[OF nz] by blast
 have bneg: "pair_grade b<0" by (rule terminal[OF b])
 have distinct: "a\<noteq>b" using apos bneg by auto
 have slope: "(of_int(-1::int)/ of_int(1::int)::rat)< of_int(0::int)/ of_int(1::int)" by simp
 have order: "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
   by (rule leadingFace_points_ordered_by_rational_slope[OF zero_less_one zero_less_one slope a b])
 have higher: "snd a<snd b" using order distinct by auto
 have araw: "a\<in>biv_support(pbw_symbol P)" using a
   by (simp add: leading_form_def weighted_component_support)
 have braw: "b\<in>biv_support(pbw_symbol P)" and bmax:
   "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 p\<le>rationalNewtonWeight 0 b"
   using b by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp)+
 have above: "\<exists>p\<in>biv_support(pbw_symbol P). snd a<snd p" using braw higher by blast
 obtain t c where left: "-1<t"
   and maximal: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a"
   and c: "c\<in>biv_support(pbw_symbol P)" and higherc: "snd a<snd c"
   and tie: "rationalNewtonWeight t c=rationalNewtonWeight t a"
   using leadingFace_exists_first_upward_tilt[where P=P and rho=1 and sigma="-1", OF zero_less_one a last above]
     by auto
 have strict_x: "fst a<fst b"
 proof -
   have bound: "fst a\<le>fst b" using bmax araw by (simp add: rationalNewtonWeight_def)
   have unequal: "fst a\<noteq>fst b"
   proof
     assume equal: "fst a=fst b"
     have abmax: "\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 p\<le>rationalNewtonWeight 0 a"
       using bmax equal by (simp add: rationalNewtonWeight_def)
     have face: "a\<in>biv_support(leading_form 1 0 P)"
       by (simp only: leadingForm_mem_iff_rational_slope[OF zero_less_one]; simp only: of_int_0
           div_0; rule conjI[OF araw abmax])
     show False using terminal[OF face] apos by arith
   qed
   show ?thesis using bound unequal by arith
 qed
 have right: "t<0"
 proof (rule ccontr)
   assume "\<not>t<0" then have nonnegative: "0\<le>t" by arith
   have product: "0\<le>t*(of_nat(snd b)- of_nat(snd a))"
     by (rule mult_nonneg_nonneg) (use nonnegative higher in auto)
   have first: "rationalNewtonWeight t b\<le>rationalNewtonWeight t a" using maximal braw by blast
   have sx: "(of_nat(fst a)::rat)< of_nat(fst b)" using strict_x by simp
   show False using product first sx by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
 qed
 have neq: "a\<noteq>c" using higherc by auto
 have entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
   using rationalSlope_two_maximizers_mem_ordered_negative_slopes[OF left right araw c _ tie neq]
     maximal
     by blast
 show ?thesis using entry by (cases "ggv_ordered_negative_face_slopes P") auto
qed

lemma counterexample_ordered_strict_crossing_of_terminal:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and terminal: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> pair_grade e<0"
 shows "\<exists>j rho s a b. j<length(ggv_ordered_negative_face_slopes P) \<and> 0<rho \<and> 0<s \<and>
   is_direction (int rho) (-int s) \<and>
   ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   in_direction (int rho) (-int s) P \<and> in_direction (int rho) (-int s) Q \<and>
   a\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   b\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd e) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd e\<le>snd b) \<and>
   0<pair_grade a \<and> pair_grade b<0"
proof -
 let ?L="ggv_ordered_negative_face_slopes P"
 let ?bad="\<lambda>i::nat. \<exists>rho s::nat. \<exists>b. i<length ?L \<and> 0<rho \<and> 0<s \<and>
   is_direction (int rho) (-int s) \<and> ?L!i=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   in_direction (int rho) (-int s) P \<and> b\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd e\<le>snd b) \<and> pair_grade b<0"
 have length: "0<length ?L"
   by (rule counterexample_negative_face_slopes_nonempty_of_horizontal_terminal[OF pair terminal])
 have exists_bad: "\<exists>i. ?bad i"
 proof -
   let ?i="length ?L-1"
   have valid: "?i<length ?L" and last: "?i+1=length ?L" using length by arith+
   have member: "?L!?i\<in>set ?L" by (rule nth_mem[OF valid])
   obtain rho s::nat where rho: "0<rho" and s: "0<s" and direction: "is_direction (int rho) (-int s)"
     and face: "in_direction (int rho) (-int s) P"
     and entry: "?L!?i=(of_int(-int s)/ of_int(int rho)::rat)"
     using ggv_ordered_negative_entry_nat_face[OF member] by blast
   obtain b where b: "b\<in>biv_support(leading_form (int rho) (-int s) P)"
     and horizontal: "b\<in>biv_support(leading_form 1 0 P)"
     and maximum: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd e\<le>snd b"
     using counterexample_last_negative_face_meets_horizontal[OF pair rho s direction last entry face]
       by blast
   have negative: "pair_grade b<0" by (rule terminal[OF horizontal])
   show ?thesis using valid rho s direction face entry b maximum negative by blast
 qed
 let ?j="LEAST i. ?bad i"
 have least_bad: "?bad ?j" by (rule LeastI_ex[where P="?bad", OF exists_bad])
 obtain rho s::nat and b where index: "?j<length ?L" and rho: "0<rho" and s: "0<s"
   and direction: "is_direction (int rho) (-int s)"
   and entry: "?L!?j=(of_int(-int s)/ of_int(int rho)::rat)"
   and face: "in_direction (int rho) (-int s) P"
   and b: "b\<in>biv_support(leading_form (int rho) (-int s) P)"
   and maximum: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd e\<le>snd b"
   and negative: "pair_grade b<0" using least_bad by blast
 have faceQ: "in_direction (int rho) (-int s) Q"
   by (rule counterexample_negative_face_direction_of_first[OF pair s direction face])
 have start: "\<exists>a. a\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd e) \<and> 0<pair_grade a"
 proof (cases "?j=0")
   case True
   obtain c where c: "c\<in>biv_support(leading_form 1 (-1) P)"
     using counterexample_diagonal_face_occupied[OF pair] by blast
   have entry0: "?L!0=(of_int(-int s)/ of_int(int rho)::rat)" using entry True by simp
   obtain a where a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
     and diagonal: "a\<in>biv_support(leading_form 1 (-1) P)"
     and minimum: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd e"
     using first_negative_face_meets_diagonal[OF rho s length entry0 face c] by blast
   have positive: "0<pair_grade a"
     by (rule counterexample_diagonal_face_grade_pos[OF pair diagonal])
   show ?thesis using a minimum positive by blast
 next
   case False
   let ?k="?j-1"
   have successor_index: "?k+1=?j" and valid: "?k<length ?L" and earlier: "?k<?j"
     using False index by arith+
   have member: "?L!?k\<in>set ?L" by (rule nth_mem[OF valid])
   obtain rho0 s0::nat where rho0: "0<rho0" and s0: "0<s0" and direction0: "is_direction (int rho0) (-int s0)"
     and face0: "in_direction (int rho0) (-int s0) P"
     and entry0: "?L!?k=(of_int(-int s0)/ of_int(int rho0)::rat)"
     using ggv_ordered_negative_entry_nat_face[OF member] by blast
   have memberj: "?L!?j\<in>set ?L" by (rule nth_mem[OF index])
   have left: "-1<(of_int(-int s0)/ of_int(int rho0)::rat)"
     using ggv_ordered_negative_slope_bounds[OF member] by (simp only: entry0; blast)
   have right: "(of_int(-int s)/ of_int(int rho)::rat)<0"
     using ggv_ordered_negative_slope_bounds[OF memberj] by (simp only: entry; blast)
   have rp0: "0<int rho0" and rp: "0<int rho" using rho0 rho by simp_all
   have next_valid: "?k+1<length ?L" using successor_index index by simp
   have next_entry: "?L!(?k+1)=(of_int(-int s)/ of_int(int rho)::rat)"
     using successor_index entry by simp
   obtain a where previous: "a\<in>biv_support(leading_form (int rho0) (-int s0) P)"
     and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
     and previous_max: "\<forall>e\<in>biv_support(leading_form (int rho0) (-int s0) P). snd e\<le>snd a"
     and minimum: "\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd e"
     using leadingFace_successor_shared_endpoint[OF rp0 rp left right next_valid entry0 next_entry face0 face]
       by blast
   have nz: "pair_grade a\<noteq>0"
     by (rule ggv_preliminary_negative_face_min_y_grade_ne_zero[OF source pair rho s direction a])
        (use minimum in blast)
   have positive: "0<pair_grade a"
   proof (rule ccontr)
     assume "\<not>0<pair_grade a"
     then have negative_a: "pair_grade a<0" using nz by arith
     have bad_previous: "?bad ?k"
       using valid rho0 s0 direction0 entry0 face0 previous previous_max negative_a by blast
     have "?j\<le>?k" by (rule Least_le[where P="?bad" and k="?k", OF bad_previous])
     then show False using earlier by arith
   qed
   show ?thesis using a minimum positive by blast
 qed
 show ?thesis using index rho s direction entry face faceQ b maximum negative start by blast
qed

lemma counterexample_ordered_strict_crossing_of_horizontal_start:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and terminal: "\<exists>a\<in>biv_support(leading_form 1 0 P).
     (\<forall>e\<in>biv_support(leading_form 1 0 P). snd a\<le>snd e) \<and> pair_grade a<0"
 shows "\<exists>j rho s a b. j<length(ggv_ordered_negative_face_slopes P) \<and> 0<rho \<and> 0<s \<and>
   is_direction (int rho) (-int s) \<and>
   ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   in_direction (int rho) (-int s) P \<and> in_direction (int rho) (-int s) Q \<and>
   a\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   b\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd a\<le>snd e) \<and>
   (\<forall>e\<in>biv_support(leading_form (int rho) (-int s) P). snd e\<le>snd b) \<and>
   0<pair_grade a \<and> pair_grade b<0"
proof -
 obtain a where a: "a\<in>biv_support(leading_form 1 0 P)"
   and minimum: "\<forall>e\<in>biv_support(leading_form 1 0 P). snd a\<le>snd e"
   and negative: "pair_grade a<0" using terminal by blast
 have all: "pair_grade e<0" if "e\<in>biv_support(leading_form 1 0 P)" for e
   by (rule horizontal_min_y_negative_all[OF a _ negative that]) (use minimum in blast)
 show ?thesis by (rule counterexample_ordered_strict_crossing_of_terminal[OF source pair all])
qed

section \<open>Paired Successor Weight Ratios\<close>

lemma counterexample_paired_successor_shared_endpoints:
 fixes P Q::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int and j::nat
 assumes pair: "is_counterexample_pair P Q" and dir1: "is_direction rho1 sigma1"
   and dir2: "is_direction rho2 sigma2" and neg1: "sigma1<0" and neg2: "sigma2<0"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
   and first: "ggv_ordered_negative_face_slopes P!j=(of_int sigma1/ of_int rho1::rat)"
   and second: "ggv_ordered_negative_face_slopes P!(j+1)=(of_int sigma2/ of_int rho2::rat)"
   and face1: "in_direction rho1 sigma1 P" and face2: "in_direction rho2 sigma2 P"
 shows "(\<exists>a. a\<in>biv_support(leading_form rho1 sigma1 P) \<and>
 a\<in>biv_support(leading_form rho2 sigma2 P) \<and>
 (\<forall>e\<in>biv_support(leading_form rho1 sigma1 P). snd e\<le>snd a) \<and>
 (\<forall>e\<in>biv_support(leading_form rho2 sigma2 P). snd a\<le>snd e)) \<and>
 (\<exists>b. b\<in>biv_support(leading_form rho1 sigma1 Q) \<and>
 b\<in>biv_support(leading_form rho2 sigma2 Q) \<and>
 (\<forall>e\<in>biv_support(leading_form rho1 sigma1 Q). snd e\<le>snd b) \<and>
 (\<forall>e\<in>biv_support(leading_form rho2 sigma2 Q). snd b\<le>snd e))"
proof -
 have rp1: "0<rho1" using dir1 neg1 by (simp add: is_direction_def; arith)
 have rp2: "0<rho2" using dir2 neg2 by (simp add: is_direction_def; arith)
 have index0: "j<length(ggv_ordered_negative_face_slopes P)" using index by arith
 have mem1: "ggv_ordered_negative_face_slopes P!j\<in>set(ggv_ordered_negative_face_slopes P)"
   by (rule nth_mem[OF index0])
 have mem2: "ggv_ordered_negative_face_slopes P!(j+1)\<in>set(ggv_ordered_negative_face_slopes P)"
   by (rule nth_mem[OF index])
 have left: "-1<(of_int sigma1/ of_int rho1::rat)"
   using ggv_ordered_negative_slope_bounds[OF mem1] by (simp only: first; blast)
 have right: "(of_int sigma2/ of_int rho2::rat)<0"
   using ggv_ordered_negative_slope_bounds[OF mem2] by (simp only: second; blast)
 have Qface1: "in_direction rho1 sigma1 Q"
   using counterexample_strict_negative_InDir_iff[OF pair dir1 neg1] face1 by blast
 have Qface2: "in_direction rho2 sigma2 Q"
   using counterexample_strict_negative_InDir_iff[OF pair dir2 neg2] face2 by blast
 have lists: "ggv_ordered_negative_face_slopes P=ggv_ordered_negative_face_slopes Q"
   by (rule ggv_ordered_negative_slopes_eq[OF pair])
 have Qindex: "j+1<length(ggv_ordered_negative_face_slopes Q)" using index by (simp only: lists)
 have Qfirst: "ggv_ordered_negative_face_slopes Q!j=(of_int sigma1/ of_int rho1::rat)"
   using first by (simp only: lists)
 have Qsecond: "ggv_ordered_negative_face_slopes Q!(j+1)=(of_int sigma2/ of_int rho2::rat)"
   using second by (simp only: lists)
 show ?thesis by (intro conjI)
   (rule leadingFace_successor_shared_endpoint[OF rp1 rp2 left right index first second face1 face2],
    rule leadingFace_successor_shared_endpoint[OF rp1 rp2 left right Qindex Qfirst Qsecond Qface1 Qface2])
qed

lemma counterexample_paired_successor_proportional_vertices:
 fixes P Q::"complex poly_operator" and rho1 s1 rho2 s2 j::nat
 assumes pair: "is_counterexample_pair P Q" and rho1: "0<rho1" and s1: "0<s1" and s2: "0<s2"
   and dir1: "is_direction (int rho1) (-int s1)" and dir2: "is_direction (int rho2) (-int s2)"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
   and first: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s1)/ of_int(int rho1)::rat)"
   and second: "ggv_ordered_negative_face_slopes P!(j+1)=(of_int(-int s2)/ of_int(int rho2)::rat)"
   and face1: "in_direction (int rho1) (-int s1) P" and face2: "in_direction (int rho2) (-int s2) P"
 shows "\<exists>a b. \<exists>n d::nat.
 a\<in>biv_support(leading_form (int rho1) (-int s1) P) \<and>
 a\<in>biv_support(leading_form (int rho2) (-int s2) P) \<and>
 b\<in>biv_support(leading_form (int rho1) (-int s1) Q) \<and>
 b\<in>biv_support(leading_form (int rho2) (-int s2) Q) \<and>
 0<n \<and> 0<d \<and> coprime d n \<and> n*fst a=d*fst b \<and> n*snd a=d*snd b"
proof -
 have neg1: "-int s1<0" and neg2: "-int s2<0" using s1 s2 by simp_all
 obtain a b where a1: "a\<in>biv_support(leading_form (int rho1) (-int s1) P)"
   and a2: "a\<in>biv_support(leading_form (int rho2) (-int s2) P)"
   and b1: "b\<in>biv_support(leading_form (int rho1) (-int s1) Q)"
   and b2: "b\<in>biv_support(leading_form (int rho2) (-int s2) Q)"
   and amax: "\<And>e. e\<in>biv_support(leading_form (int rho1) (-int s1) P) \<Longrightarrow> snd e\<le>snd a"
   and bmax: "\<And>e. e\<in>biv_support(leading_form (int rho1) (-int s1) Q) \<Longrightarrow> snd e\<le>snd b"
   using counterexample_paired_successor_shared_endpoints[OF pair dir1 dir2 neg1 neg2 index first second face1 face2]
     by blast
 obtain n d where n: "0<n" and d: "0<d" and cop: "coprime d n"
   and x: "n*fst a=d*fst b" and y: "n*snd a=d*snd b"
   using counterexample_negative_face_maxima_proportional[OF pair rho1 s1 dir1 a1 b1 amax bmax]
     by blast
 show ?thesis using a1 a2 b1 b2 n d cop x y by blast
qed

lemma counterexample_paired_successor_common_weight_ratio:
 fixes P Q::"complex poly_operator" and rho1 s1 rho2 s2 j::nat
 assumes pair: "is_counterexample_pair P Q" and rho1: "0<rho1" and s1: "0<s1" and s2: "0<s2"
   and dir1: "is_direction (int rho1) (-int s1)" and dir2: "is_direction (int rho2) (-int s2)"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
   and first: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s1)/ of_int(int rho1)::rat)"
   and second: "ggv_ordered_negative_face_slopes P!(j+1)=(of_int(-int s2)/ of_int(int rho2)::rat)"
   and face1: "in_direction (int rho1) (-int s1) P" and face2: "in_direction (int rho2) (-int s2) P"
 shows "\<exists>n d::nat. 0<n \<and> 0<d \<and> coprime d n \<and>
 v_degree (int rho1) (-int s1) P*int n=v_degree (int rho1) (-int s1) Q*int d \<and>
 v_degree (int rho2) (-int s2) P*int n=v_degree (int rho2) (-int s2) Q*int d"
proof -
 obtain a b n d where a1: "a\<in>biv_support(leading_form (int rho1) (-int s1) P)"
   and a2: "a\<in>biv_support(leading_form (int rho2) (-int s2) P)"
   and b1: "b\<in>biv_support(leading_form (int rho1) (-int s1) Q)"
   and b2: "b\<in>biv_support(leading_form (int rho2) (-int s2) Q)"
   and n: "0<n" and d: "0<d" and cop: "coprime d n"
   and x: "n*fst a=d*fst b" and y: "n*snd a=d*snd b"
   using counterexample_paired_successor_proportional_vertices[OF pair rho1 s1 s2 dir1 dir2 index first second face1 face2]
     by blast
 have weights: "v_degree (int rho1) (-int s1) P*int n=v_degree (int rho1) (-int s1) Q*int d \<and>
   v_degree (int rho2) (-int s2) P*int n=v_degree (int rho2) (-int s2) Q*int d"
   by (rule paired_face_points_common_weight_ratio[
     where P=P and Q=Q and a=a and b=b and n=n and d=d,
     OF a1 a2 b1 b2 x y])
 show ?thesis by (rule exI[where x=n], rule exI[where x=d])
   (intro conjI n d cop conjunct1[OF weights] conjunct2[OF weights])
qed

lemma counterexample_ordered_adjacent_common_weight_ratio:
 fixes P Q::"complex poly_operator" and j::nat
 assumes pair: "is_counterexample_pair P Q"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
 shows "\<exists>n d::nat. 0<n \<and> 0<d \<and> coprime d n \<and>
 v_degree (rational_denominator(ggv_ordered_negative_face_slopes P!j))
   (rational_numerator(ggv_ordered_negative_face_slopes P!j)) P*int n=
 v_degree (rational_denominator(ggv_ordered_negative_face_slopes P!j))
   (rational_numerator(ggv_ordered_negative_face_slopes P!j)) Q*int d \<and>
 v_degree (rational_denominator(ggv_ordered_negative_face_slopes P!(j+1)))
   (rational_numerator(ggv_ordered_negative_face_slopes P!(j+1))) P*int n=
 v_degree (rational_denominator(ggv_ordered_negative_face_slopes P!(j+1)))
   (rational_numerator(ggv_ordered_negative_face_slopes P!(j+1))) Q*int d"
proof -
 let ?L="ggv_ordered_negative_face_slopes P"
 have index0: "j<length ?L" using index by arith
 have m1: "?L!j\<in>set ?L" by (rule nth_mem[OF index0])
 have m2: "?L!(j+1)\<in>set ?L" by (rule nth_mem[OF index])
 obtain rho1 s1::nat where rho1: "0<rho1" and s1: "0<s1"
   and dir1: "is_direction (int rho1) (-int s1)" and face1: "in_direction (int rho1) (-int s1) P"
   and first: "?L!j=(of_int(-int s1)/ of_int(int rho1)::rat)"
   and r1: "int rho1=rational_denominator(?L!j)" and n1: "-int s1=rational_numerator(?L!j)"
   using ggv_ordered_negative_entry_nat_face[OF m1] by blast
 obtain rho2 s2::nat where s2: "0<s2"
   and dir2: "is_direction (int rho2) (-int s2)" and face2: "in_direction (int rho2) (-int s2) P"
   and second: "?L!(j+1)=(of_int(-int s2)/ of_int(int rho2)::rat)"
   and r2: "int rho2=rational_denominator(?L!(j+1))" and n2: "-int s2=rational_numerator(?L!(j+1))"
   using ggv_ordered_negative_entry_nat_face[OF m2] by blast
 show ?thesis
   using counterexample_paired_successor_common_weight_ratio[OF pair rho1 s1 s2 dir1 dir2 index first second face1 face2]
   by (simp only: r1 n1 r2 n2)
qed

section \<open>Ordered Global Weight Ratio\<close>

definition ggv_negative_face_pair_ratio::"complex poly_operator\<Rightarrow>complex poly_operator\<Rightarrow>rat\<Rightarrow>rat" where
 "ggv_negative_face_pair_ratio = (\<lambda>(P::complex poly_operator) (Q::complex poly_operator) (t::rat).
 of_int(v_degree (rational_denominator t)(rational_numerator t) Q)/
 of_int(v_degree (rational_denominator t)(rational_numerator t) P))"

lemma face_ratio_of_integer_weight_equation:
 fixes p q::int and n d::nat
 assumes p: "p\<noteq>0" and d: "d\<noteq>0" and equation: "p*int n=q*int d"
 shows "(of_int q/ of_int p::rat)= of_nat n/ of_nat d"
proof -
 have converted: "(of_int p::rat)* of_nat n= of_int q* of_nat d"
   using arg_cong[where f="\<lambda>z::int. of_int z::rat", OF equation] by simp
 have pnz: "(of_int p::rat)\<noteq>0" and dnz: "(of_nat d::rat)\<noteq>0" using p d by simp_all
 show ?thesis using converted pnz dnz by (simp add: field_simps mult.commute)
qed

lemma counterexample_ordered_adjacent_ratio_eq:
 fixes P Q::"complex poly_operator" and j::nat
 assumes pair: "is_counterexample_pair P Q"
   and index: "j+1<length(ggv_ordered_negative_face_slopes P)"
 shows "ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!j)=
   ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!(j+1))"
proof -
 let ?L="ggv_ordered_negative_face_slopes P"
 have i0: "j<length ?L" using index by arith
 have m1: "?L!j\<in>set ?L" by (rule nth_mem[OF i0])
 have m2: "?L!(j+1)\<in>set ?L" by (rule nth_mem[OF index])
 have dir1: "is_direction(rational_denominator(?L!j))(rational_numerator(?L!j))"
   using ggv_ordered_negative_entry_canonical_face[OF m1] by blast
 have dir2: "is_direction(rational_denominator(?L!(j+1)))(rational_numerator(?L!(j+1)))"
   using ggv_ordered_negative_entry_canonical_face[OF m2] by blast
 have p1: "v_degree(rational_denominator(?L!j))(rational_numerator(?L!j)) P\<noteq>0"
   using counterexample_vDeg_pos_all_directions[OF pair dir1] by arith
 have p2: "v_degree(rational_denominator(?L!(j+1)))(rational_numerator(?L!(j+1))) P\<noteq>0"
   using counterexample_vDeg_pos_all_directions[OF pair dir2] by arith
 obtain n d where dp: "0<d" and e1:
   "v_degree(rational_denominator(?L!j))(rational_numerator(?L!j)) P*int n=
    v_degree(rational_denominator(?L!j))(rational_numerator(?L!j)) Q*int d"
   and e2: "v_degree(rational_denominator(?L!(j+1)))(rational_numerator(?L!(j+1))) P*int n=
    v_degree(rational_denominator(?L!(j+1)))(rational_numerator(?L!(j+1))) Q*int d"
   using counterexample_ordered_adjacent_common_weight_ratio[OF pair index] by blast
 have dnz: "d\<noteq>0" using dp by arith
 have r1: "ggv_negative_face_pair_ratio P Q (?L!j)=(of_nat n/ of_nat d::rat)"
   unfolding ggv_negative_face_pair_ratio_def
     by (rule face_ratio_of_integer_weight_equation[OF p1 dnz e1])
 have r2: "ggv_negative_face_pair_ratio P Q (?L!(j+1))=(of_nat n/ of_nat d::rat)"
   unfolding ggv_negative_face_pair_ratio_def
     by (rule face_ratio_of_integer_weight_equation[OF p2 dnz e2])
 show ?thesis using r1 r2 by simp
qed

lemma counterexample_ordered_ratio_eq_first:
 fixes P Q::"complex poly_operator" and i::nat
 assumes pair: "is_counterexample_pair P Q"
   and index: "i<length(ggv_ordered_negative_face_slopes P)"
 shows "ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!i)=
   ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!0)"
 using index
proof (induction i)
 case 0 show ?case by simp
next
 case (Suc k)
 have k: "k<length(ggv_ordered_negative_face_slopes P)" using Suc.prems by arith
 have next_index: "k+1<length(ggv_ordered_negative_face_slopes P)"
   using Suc.prems by (simp only: Suc_eq_plus1)
 have adjacent: "ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!k)=
   ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!Suc k)"
   using counterexample_ordered_adjacent_ratio_eq[where P=P and Q=Q and j=k, OF pair next_index]
   by (simp only: Suc_eq_plus1)
 show ?case by (rule trans[OF adjacent[symmetric] Suc.IH[OF k]])
qed

lemma counterexample_ordered_ratio_eq_horizontal:
 fixes P Q::"complex poly_operator" and i::nat
 assumes pair: "is_counterexample_pair P Q"
   and index: "i<length(ggv_ordered_negative_face_slopes P)"
 shows "ggv_negative_face_pair_ratio P Q (ggv_ordered_negative_face_slopes P!i)=
   (of_int(v_degree 1 0 Q)/ of_int(v_degree 1 0 P)::rat)"
proof -
 let ?L="ggv_ordered_negative_face_slopes P" let ?j="length ?L-1" let ?t="?L!?j"
 have j: "?j<length ?L" and last: "?j+1=length ?L" using index by arith+
 have member: "?t\<in>set ?L" by (rule nth_mem[OF j])
 obtain rho s::nat where rho: "0<rho" and s: "0<s" and direction: "is_direction(int rho)(-int s)"
   and face: "in_direction(int rho)(-int s) P"
   and entry: "?t=(of_int(-int s)/ of_int(int rho)::rat)"
   and denominator: "int rho=rational_denominator ?t" and numerator: "-int s=rational_numerator ?t"
   using ggv_ordered_negative_entry_nat_face[OF member] by blast
 obtain n d where dp: "0<d" and negative_equation:
   "v_degree(int rho)(-int s) P*int n=v_degree(int rho)(-int s) Q*int d"
   and horizontal_equation: "v_degree 1 0 P*int n=v_degree 1 0 Q*int d"
   using counterexample_last_negative_horizontal_common_weight_ratio[OF pair rho s direction last entry face]
     by blast
 have pnz: "v_degree(int rho)(-int s) P\<noteq>0"
   using counterexample_vDeg_pos_all_directions[OF pair direction] by arith
 have horizontal: "is_direction 1 0" by (simp add: is_direction_def)
 have hnz: "v_degree 1 0 P\<noteq>0"
   using counterexample_vDeg_pos_all_directions[OF pair horizontal] by arith
 have dnz: "d\<noteq>0" using dp by arith
 have nr: "ggv_negative_face_pair_ratio P Q ?t=(of_nat n/ of_nat d::rat)"
   unfolding ggv_negative_face_pair_ratio_def
   by (simp only: denominator[symmetric] numerator[symmetric];
       rule face_ratio_of_integer_weight_equation[OF pnz dnz negative_equation])
 have hr: "(of_int(v_degree 1 0 Q)/ of_int(v_degree 1 0 P)::rat)= of_nat n/ of_nat d"
   by (rule face_ratio_of_integer_weight_equation[OF hnz dnz horizontal_equation])
 have first: "ggv_negative_face_pair_ratio P Q (?L!i)=ggv_negative_face_pair_ratio P Q (?L!0)"
   by (rule counterexample_ordered_ratio_eq_first[OF pair index])
 have lastfirst: "ggv_negative_face_pair_ratio P Q ?t=ggv_negative_face_pair_ratio P Q (?L!0)"
   by (rule counterexample_ordered_ratio_eq_first[OF pair j])
 show ?thesis using first lastfirst nr hr by simp
qed

lemma counterexample_native_negative_ratio_eq_horizontal:
 fixes P Q::"complex poly_operator" and rho s j::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho"
   and direction: "is_direction(int rho)(-int s)"
   and index: "j<length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
 shows "(of_int(v_degree(int rho)(-int s) Q)/ of_int(v_degree(int rho)(-int s) P)::rat)=
   of_int(v_degree 1 0 Q)/ of_int(v_degree 1 0 P)"
proof -
 let ?t="ggv_ordered_negative_face_slopes P!j"
 have member: "?t\<in>set(ggv_ordered_negative_face_slopes P)" by (rule nth_mem[OF index])
 have canon: "is_direction(rational_denominator ?t)(rational_numerator ?t)" and cp:
   "0<rational_denominator ?t"
   using ggv_ordered_negative_entry_canonical_face[OF member] by blast+
 have rp: "0<int rho" using rho by simp
 have slope:
   "(of_int(-int s)/ of_int(int rho)::rat)= of_int(rational_numerator ?t)/ of_int(rational_denominator ?t)"
   by (simp only: rational_direction_ratio entry[symmetric])
 have normalized: "int rho=rational_denominator ?t \<and> -int s=rational_numerator ?t"
   by (rule ggv_primitive_negative_normal_unique[OF direction canon rp cp slope])
 show ?thesis using counterexample_ordered_ratio_eq_horizontal[OF pair index] normalized
   by (simp add: ggv_negative_face_pair_ratio_def)
qed

lemma subrectangular_totalDeg_eq:
 fixes P::"complex poly_operator" and a b::nat
 assumes rectangle: "is_subrectangular_at P a b"
 shows "total_degree P=a+b"
proof -
 have corner: "(a,b)\<in>biv_support(pbw_symbol P)" and bounded:
   "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
   using rectangle unfolding is_subrectangular_at_def by blast+
 have member: "a+b\<in>insert 0 ((\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P))"
   using imageI[OF corner, where f="\<lambda>e. fst e+snd e"] by simp
 have upper: "z\<le>a+b" if z: "z\<in>insert 0 ((\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P))" for z
 proof (cases "z=0")
  case True then show ?thesis by simp
 next
  case False
  have image: "z\<in>(\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P)" using z False by auto
  obtain e where e: "e\<in>biv_support(pbw_symbol P)" and eq: "z=fst e+snd e"
    by (rule imageE[OF image]) metis
  have e_bound: "fst e\<le>a \<and> snd e\<le>b" by (rule bounded[OF e])
  show ?thesis using e_bound by (simp only: eq; arith)
 qed
 show ?thesis unfolding total_degree_def
 proof (rule Max_eqI)
  show "finite(insert 0 ((\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P)))" by simp
  show "z\<le>a+b" if "z\<in>insert 0 ((\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P))" for z
    by (rule upper[OF that])
  show "a+b\<in>insert 0 ((\<lambda>e. fst e+snd e)`biv_support(pbw_symbol P))" by (rule member)
 qed
qed

lemma counterexample_subrectangular_negative_total_degree_ratio:
 fixes P Q::"complex poly_operator" and rho s j a b u v::nat
 assumes pair: "is_counterexample_pair P Q" and rho: "0<rho"
   and direction: "is_direction(int rho)(-int s)"
   and index: "j<length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
   and a: "0<a" and P: "is_subrectangular_at P a b" and Q: "is_subrectangular_at Q u v"
   and proportion: "a*v=b*u"
 shows "v_degree(int rho)(-int s) Q*int(total_degree P)=
   v_degree(int rho)(-int s) P*int(total_degree Q)"
proof -
 have ratio:
   "(of_int(v_degree(int rho)(-int s) Q)/ of_int(v_degree(int rho)(-int s) P)::rat)= of_nat u/ of_nat a"
   using counterexample_native_negative_ratio_eq_horizontal[OF pair rho direction index entry]
     subrectangular_v_degree[OF P] subrectangular_v_degree[OF Q] by simp
 have positive: "0<v_degree(int rho)(-int s) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have pnz: "(of_int(v_degree(int rho)(-int s) P)::rat)\<noteq>0" using positive by simp
 have anz: "(of_nat a::rat)\<noteq>0" using a by simp
 have rational_cross:
   "(of_int(v_degree(int rho)(-int s) Q)::rat)* of_nat a= of_nat u* of_int(v_degree(int rho)(-int s) P)"
   using ratio pnz anz by (simp add: field_simps mult.commute)
 have lifted_cross: "(of_int(v_degree(int rho)(-int s) Q*int a)::rat)=
     of_int(int u*v_degree(int rho)(-int s) P)"
   using rational_cross by (simp only: of_int_mult of_int_of_nat_eq)
 have cross: "v_degree(int rho)(-int s) Q*int a=int u*v_degree(int rho)(-int s) P"
   using lifted_cross by (simp only: of_int_eq_iff)
 have proportional: "int a*int v=int b*int u" using proportion
   by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
 have multiplier:
   "int a*(v_degree(int rho)(-int s) Q*int(a+b)-v_degree(int rho)(-int s) P*int(u+v))=0"
 proof -
   have "int a*(v_degree(int rho)(-int s) Q*int(a+b)-v_degree(int rho)(-int s) P*int(u+v))=
     (v_degree(int rho)(-int s) Q*int a-int u*v_degree(int rho)(-int s) P)*int(a+b)+
     v_degree(int rho)(-int s) P*(int b*int u-int a*int v)" by (simp add: algebra_simps)
   also have "...=0" by (simp only: cross proportional; simp)
   finally show ?thesis .
 qed
 have cancellation: "v_degree(int rho)(-int s) Q*int(a+b)=v_degree(int rho)(-int s) P*int(u+v)"
   using multiplier a by auto
 show ?thesis
   by (simp only: subrectangular_totalDeg_eq[OF P] subrectangular_totalDeg_eq[OF Q];
       rule cancellation)
qed

end
