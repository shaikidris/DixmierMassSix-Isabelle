theory Face_Slope_Geometry
  imports "HOL.Rat" "HOL-Computational_Algebra.Polynomial" Bivariate_Weighted_Symbols
    "HOL-Computational_Algebra.Primes"
begin

text \<open>Upward/downward tilts, corner finite directions, face order geometry, rational
leading faces, finite face slopes, and primitive direction arithmetic.\<close>

section \<open>Finite First Upward Tilt\<close>

text \<open>Finite minimum-gap existence for the first upward supporting tilt of a finite
Newton support.\<close>

lemma finiteSupport_exists_first_upward_tilt:
 fixes S::"'a set" and y::"'a\<Rightarrow>nat" and w::"'a\<Rightarrow>rat" and V::rat and M::nat
 assumes finite: "finite S" and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
   and endpt: "\<And>p. p\<in>S \<Longrightarrow> w p=V \<Longrightarrow> y p\<le>M"
   and above: "\<exists>p\<in>S. M<y p"
 shows "\<exists>t::rat. 0<t \<and> (\<forall>p\<in>S. w p+t*of_nat(y p)\<le>V+t*of_nat M) \<and>
   (\<exists>B\<in>S. M<y B \<and> w B+t*of_nat(y B)=V+t*of_nat M)"
proof -
 let ?L="{p\<in>S. M<y p}"
 let ?gap="\<lambda>p. (V-w p)/(of_nat(y p)-of_nat M)"
 let ?values="?gap ` ?L"
 have Lfinite: "finite ?L" using finite by simp
 have nonempty: "?L\<noteq>{}" using above by blast
 have gap_positive: "0<?gap p" if p: "p\<in>?L" for p
 proof -
   have member: "p\<in>S" and higher: "M<y p" using p by auto
   have strict: "w p<V" using top[OF member] endpt[OF member] higher by fastforce
   have denominator: "(0::rat)<of_nat(y p)-of_nat M" using higher by simp
   show ?thesis by (rule divide_pos_pos) (use strict denominator in simp_all)
 qed
 have finite_values: "finite ?values" using Lfinite by simp
 have values_nonempty: "?values\<noteq>{}" using nonempty by simp
 have minimum: "Min ?values\<in>?values" by (rule Min_in[OF finite_values values_nonempty])
 obtain B where image_eq: "Min ?values=?gap B" and B: "B\<in>?L"
   using minimum by (rule imageE)
 have minimum_B: "?gap B=Min ?values" by (rule sym[OF image_eq])
 let ?t="Min ?values"
 have positive: "0<?t" using gap_positive[OF B] by (simp only: minimum_B)
 have bound: "w p+?t*of_nat(y p)\<le>V+?t*of_nat M" if p: "p\<in>S" for p
 proof (cases "M<y p")
   case True
   have member: "p\<in>?L" using p True by simp
   have image_member: "?gap p\<in>?values" by (rule imageI[OF member])
   have least: "?t\<le>?gap p" by (rule Min_le[OF finite_values image_member])
   have denominator: "(0::rat)<of_nat(y p)-of_nat M" using True by simp
   have product: "?t*(of_nat(y p)-of_nat M)\<le>V-w p"
     using least by (simp only: pos_le_divide_eq[OF denominator])
   show ?thesis using product by (simp add: algebra_simps)
 next
   case False
   have order: "(of_nat(y p)::rat)\<le>of_nat M" using False by simp
   have multiply: "?t*of_nat(y p)\<le>?t*of_nat M"
     by (rule mult_left_mono[OF order]) (use positive in simp)
   show ?thesis using top[OF p] multiply by arith
 qed
 have Bmember: "B\<in>S" and higher: "M<y B" using B by auto
 have denominator: "(of_nat(y B)::rat)-of_nat M\<noteq>0" using higher by simp
 have product: "V-w B=?t*(of_nat(y B)-of_nat M)"
   using minimum_B by (simp only: nonzero_divide_eq_eq[OF denominator])
 have tie: "w B+?t*of_nat(y B)=V+?t*of_nat M" using product by algebra
 show ?thesis by (intro exI[of _ ?t]) (use positive bound Bmember higher tie in blast)
qed

lemma finiteSupport_before_upward_tilt_old_endpoint:
 fixes S::"'a set" and y::"'a\<Rightarrow>nat" and w::"'a\<Rightarrow>rat" and V u tFirst::rat and M::nat
 assumes positive: "0<u" and before: "u<tFirst"
   and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
   and first: "\<And>p. p\<in>S \<Longrightarrow> w p+tFirst*of_nat(y p)\<le>V+tFirst*of_nat M"
   and p: "p\<in>S" and tie: "w p+u*of_nat(y p)=V+u*of_nat M"
 shows "y p=M \<and> w p=V"
proof -
 have lower: "(of_nat M::rat)\<le>of_nat(y p)"
 proof (rule ccontr)
   assume bad: "\<not>(of_nat M::rat)\<le>of_nat(y p)"
   have product: "0<u*(of_nat M-of_nat(y p))" by (rule mult_pos_pos) (use positive bad in auto)
   show False using top[OF p] tie product by (simp add: algebra_simps; arith)
 qed
 have upper: "(of_nat(y p)::rat)\<le>of_nat M"
 proof (rule ccontr)
   assume bad: "\<not>(of_nat(y p)::rat)\<le>of_nat M"
   have product: "0<(tFirst-u)*(of_nat(y p)-of_nat M)"
     by (rule mult_pos_pos) (use before bad in auto)
   show False using first[OF p] tie product by (simp add: algebra_simps; arith)
 qed
 have equal: "y p=M" using lower upper by simp
 show ?thesis using equal tie by simp
qed

lemma finiteSupport_first_upward_tilt_le_later:
 fixes S::"'a set" and y::"'a\<Rightarrow>nat" and w::"'a\<Rightarrow>rat" and V tFirst tLater::rat and M::nat
 assumes first: "\<And>p. p\<in>S \<Longrightarrow> w p+tFirst*of_nat(y p)\<le>V+tFirst*of_nat M"
   and b: "b\<in>S" and higher: "M<y b"
   and later: "V+tLater*of_nat M\<le>w b+tLater*of_nat(y b)"
 shows "tFirst\<le>tLater"
proof (rule ccontr)
 assume bad: "\<not>tFirst\<le>tLater"
 have product: "0<(tFirst-tLater)*(of_nat(y b)-of_nat M)"
   by (rule mult_pos_pos) (use bad higher in auto)
 show False using first[OF b] later product by (simp add: algebra_simps; arith)
qed

section \<open>Primitive Direction Arithmetic\<close>

lemma primitive_direction_of_weight_line:
 fixes rho s a b :: nat
 assumes rp: "0<rho" and ap: "0<a" and cop: "coprime rho s"
   and line: "rho*a=s*b"
 shows "rho=b div gcd a b \<and> s=a div gcd a b"
proof -
 have dvd: "rho dvd b*s" using line by (metis dvd_triv_left mult.commute)
 have rb: "rho dvd b" using dvd by (simp only: coprime_dvd_mult_left_iff[OF cop])
 define k where "k=b div rho"
 have b: "b=rho*k" using rb by (simp add: k_def)
 have kp: "0<k"
 proof (rule ccontr)
  assume "\<not>0<k"
  then have "k=0" by simp
  then have "rho*a=0" using line b by simp
  with rp ap show False by simp
 qed
 have eq: "rho*a=rho*(s*k)" using line b by (simp add: algebra_simps)
 have a: "a=s*k" using eq rp by simp
 have g: "gcd a b=k" using cop by (simp add: a b gcd_mult_right gcd.commute)
 show ?thesis unfolding g using kp by (simp add: a b)
qed
lemma nonprimitive_control:
 "(4::nat)*3=6*2 \<and> (4::nat)\<noteq>2 div gcd 3 2"
 by simp
lemma zero_vector_control:
 "(2::nat)*0=3*0 \<and> (2::nat)\<noteq>0 div gcd 0 0"
 by simp

section \<open>Corner Finite Directions\<close>

definition corner_admissible_directions :: "nat \<Rightarrow> (int\<times>int) set" where
  "corner_admissible_directions l={v. is_direction (fst v) (snd v) \<and>
    snd v\<le>0 \<and> fst v dvd int l}"

lemma corner_admissible_directions_finite:
  assumes l: "0<l"
  shows "finite (corner_admissible_directions l)"
proof -
  have box: "corner_admissible_directions l\<subseteq>{1..int l}\<times>{1-int l..0}"
  proof
    fix v assume v: "v\<in>corner_admissible_directions l"
    have sum: "0<fst v+snd v" and nonpositive: "snd v\<le>0" and divides: "fst v dvd int l"
      using v by (auto simp: corner_admissible_directions_def is_direction_def)
    have first_positive: "0<fst v" using sum nonpositive by arith
    have index_positive: "0<int l" using l by simp
    have first_upper: "fst v\<le>int l" by (rule zdvd_imp_le[OF divides index_positive])
    have first_lower: "1\<le>fst v" using first_positive by arith
    have second_lower: "1-int l\<le>snd v" using sum first_upper by arith
    show "v\<in>{1..int l}\<times>{1-int l..0}"
      using first_lower first_upper second_lower nonpositive by (cases v) auto
  qed
  show ?thesis by (rule finite_subset[OF box]) simp
qed

lemma corner_no_infinite_descending_directions:
  fixes v :: "nat \<Rightarrow> int\<times>int"
  assumes l: "0<l"
    and admissible: "\<And>n. v n\<in>corner_admissible_directions l"
    and decreasing: "\<And>n. of_int (snd (v (n+1))) / of_int (fst (v (n+1))) <
      (of_int (snd (v n)) / of_int (fst (v n))::rat)"
  shows False
proof -
  let ?slope = "\<lambda>p::int\<times>int. (of_int(snd p)/of_int(fst p)::rat)"
  let ?S = "range v"
  have subset: "?S\<subseteq>corner_admissible_directions l" using admissible by auto
  have finiteS: "finite ?S"
    by (rule finite_subset[OF subset corner_admissible_directions_finite[OF l]])
  have finite_image: "finite (?slope ` ?S)" using finiteS by simp
  have nonempty: "?slope ` ?S\<noteq>{}" by auto
  have attained: "Min (?slope ` ?S)\<in>?slope ` ?S"
    by (rule Min_in[OF finite_image nonempty])
  obtain n where minimum: "?slope (v n)=Min (?slope ` ?S)" using attained by auto
  have lower: "Min (?slope ` ?S)\<le>?slope (v (n+1))"
    by (rule Min_le[OF finite_image]) auto
  show False using lower decreasing[of n] minimum by auto
qed

lemma corner_no_total_lower_successor:
  fixes S :: "(int\<times>int) set"
  assumes l: "0<l" and subset: "S\<subseteq>corner_admissible_directions l" and nonempty: "S\<noteq>{}"
    and successor: "\<And>v. v\<in>S \<Longrightarrow> \<exists>w\<in>S.
      of_int(snd w)/of_int(fst w)<(of_int(snd v)/of_int(fst v)::rat)"
  shows False
proof -
  let ?slope = "\<lambda>p::int\<times>int. (of_int(snd p)/of_int(fst p)::rat)"
  have finiteS: "finite S"
    by (rule finite_subset[OF subset corner_admissible_directions_finite[OF l]])
  have finite_image: "finite (?slope ` S)" using finiteS by simp
  have nonempty_image: "?slope ` S\<noteq>{}" using nonempty by auto
  have attained: "Min (?slope ` S)\<in>?slope ` S" by (rule Min_in[OF finite_image nonempty_image])
  obtain v where v: "v\<in>S" and minimum: "?slope v=Min (?slope ` S)" using attained by auto
  obtain w where w: "w\<in>S" and smaller: "?slope w<?slope v" using successor[OF v] by blast
  have lower: "Min (?slope ` S)\<le>?slope w" by (rule Min_le[OF finite_image]) (use w in auto)
  show False using smaller lower minimum by auto
qed

section \<open>Face Order Geometry\<close>

definition real_newton_weight::"real \<Rightarrow> real \<Rightarrow> (nat\<times>nat) \<Rightarrow> real" where
 "real_newton_weight rho sigma a=rho*of_nat(fst a)+sigma*of_nat(snd a)"
definition real_exposed_face::"real \<Rightarrow> real \<Rightarrow> (nat\<times>nat) set \<Rightarrow> (nat\<times>nat) set" where
 "real_exposed_face rho sigma S={a\<in>S. \<forall>b\<in>S. real_newton_weight rho sigma b\<le>real_newton_weight rho sigma a}"

lemma real_exposed_points_ordered:
 fixes S::"(nat\<times>nat) set" and t1 t2::real
 assumes slope: "t1<t2" and a: "a\<in>real_exposed_face 1 t1 S"
   and b: "b\<in>real_exposed_face 1 t2 S"
 shows "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
proof -
 have ab: "of_nat(fst b)+t1*of_nat(snd b)\<le>of_nat(fst a)+t1*of_nat(snd a)"
   and ba: "of_nat(fst a)+t2*of_nat(snd a)\<le>of_nat(fst b)+t2*of_nat(snd b)"
   using a b by (auto simp: real_exposed_face_def real_newton_weight_def)
 have order: "(of_nat(snd a)::real)\<le>of_nat(snd b)"
 proof (rule ccontr)
   assume "\<not>(of_nat(snd a)::real)\<le>of_nat(snd b)"
   then have reverse: "(of_nat(snd b)::real)<of_nat(snd a)" by simp
   have positive: "0<(t2-t1)*(of_nat(snd a)-of_nat(snd b))"
     by (rule mult_pos_pos) (use slope reverse in auto)
   show False using positive ab ba by (simp add: algebra_simps; linarith)
 qed
 have same: "a=b" if y: "snd a=snd b"
 proof -
   have x: "fst a=fst b" using ab ba y by simp
   show ?thesis using x y by (simp add: prod_eq_iff)
 qed
 show ?thesis using order same by auto
qed

lemma leadingForm_mem_normalized_real_face:
 fixes P::"complex poly_operator" and rho sigma::int and a::"nat\<times>nat"
 assumes rho: "0<rho"
 shows "a\<in>biv_support(leading_form rho sigma P) \<longleftrightarrow>
   a\<in>real_exposed_face 1 (of_int sigma/of_int rho) (biv_support(pbw_symbol P))"
proof -
 let ?S="biv_support(pbw_symbol P)"
 have positive: "(0::real)<of_int rho" using rho by simp
 have scale: "(of_int(pair_weight rho sigma x)::real)=
   of_int rho*real_newton_weight 1 (of_int sigma/of_int rho) x" for x
   using rho by (simp add: pair_weight_def real_newton_weight_def algebra_simps)
 have order: "pair_weight rho sigma x\<le>pair_weight rho sigma y \<longleftrightarrow>
   real_newton_weight 1 (of_int sigma/of_int rho) x\<le>real_newton_weight 1 (of_int sigma/of_int rho) y" for x y
 proof -
   have cast: "pair_weight rho sigma x\<le>pair_weight rho sigma y \<longleftrightarrow>
     (of_int(pair_weight rho sigma x)::real)\<le>of_int(pair_weight rho sigma y)" by simp
   show ?thesis by (simp only: cast scale mult_le_cancel_left_pos[OF positive])
 qed
 have integer_max: "a\<in>biv_support(leading_form rho sigma P) \<longleftrightarrow>
   a\<in>?S \<and> (\<forall>b\<in>?S. pair_weight rho sigma b\<le>pair_weight rho sigma a)"
 proof
   assume face: "a\<in>biv_support(leading_form rho sigma P)"
   have raw: "a\<in>?S" and weight: "pair_weight rho sigma a=v_degree rho sigma P"
     using face by (auto simp: leading_form_def weighted_component_support)
   have nonempty: "?S\<noteq>{}" using raw by blast
   have maximum: "v_degree rho sigma P=Max(pair_weight rho sigma ` ?S)"
     using nonempty by (simp add: v_degree_def weighted_degree_def)
   have upper: "pair_weight rho sigma b\<le>pair_weight rho sigma a" if "b\<in>?S" for b
     unfolding weight maximum by (rule Max_ge) (simp, rule imageI[OF that])
   show "a\<in>?S \<and> (\<forall>b\<in>?S. pair_weight rho sigma b\<le>pair_weight rho sigma a)"
     using raw upper by blast
 next
   assume data: "a\<in>?S \<and> (\<forall>b\<in>?S. pair_weight rho sigma b\<le>pair_weight rho sigma a)"
   have raw: "a\<in>?S" and upper: "\<And>b. b\<in>?S \<Longrightarrow> pair_weight rho sigma b\<le>pair_weight rho sigma a"
     using data by blast+
   have member: "pair_weight rho sigma a\<in>pair_weight rho sigma ` ?S" by (rule imageI[OF raw])
   have maximum: "Max(pair_weight rho sigma ` ?S)=pair_weight rho sigma a"
     by (rule Max_eqI) (simp, use upper in auto, rule member)
   have nonempty: "?S\<noteq>{}" using raw by blast
   have weight: "pair_weight rho sigma a=v_degree rho sigma P"
     using nonempty maximum by (simp add: v_degree_def weighted_degree_def)
   show "a\<in>biv_support(leading_form rho sigma P)"
     using raw weight by (simp add: leading_form_def weighted_component_support)
 qed
 show ?thesis by (simp only: integer_max real_exposed_face_def mem_Collect_eq order)
qed

lemma leadingFace_points_ordered_by_slope:
 fixes P::"complex poly_operator" and rho1 sigma1 rho2 sigma2::int
 assumes rho1: "0<rho1" and rho2: "0<rho2"
   and slope: "(of_int sigma1/of_int rho1::real)<of_int sigma2/of_int rho2"
   and a: "a\<in>biv_support(leading_form rho1 sigma1 P)"
   and b: "b\<in>biv_support(leading_form rho2 sigma2 P)"
 shows "snd a\<le>snd b \<and> (snd a=snd b \<longrightarrow> a=b)"
 by (rule real_exposed_points_ordered[OF slope])
   (use a b
       in \<open>simp_all only: leadingForm_mem_normalized_real_face[OF rho1] leadingForm_mem_normalized_real_face[OF rho2]\<close>)

section \<open>Pure Power Arithmetic\<close>

lemma purePower_rho_pos:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "0<rho"
 using equation by (cases rho) auto

lemma purePower_s_lt_rho:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "s<rho"
proof -
 have q1: "q-1+1=q" using q by arith
 have split: "q*rho=(q-1)*rho+rho"
  using arg_cong[OF q1, where f="\<lambda>x. x*rho"] by (simp add: distrib_right)
 show ?thesis
 proof (rule ccontr)
  assume "\<not>s<rho"
  then have "rho\<le>s" by arith
  then have product: "q*rho\<le>q*s" by (rule mult_le_mono2)
  show False using split equation product by arith
 qed
qed

lemma purePower_horizontal_parameters:
 fixes q rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*0+1"
 shows "q=2 \<and> rho=1"
proof -
 have one: "(q-1)*rho=1" using equation by simp
 have d1: "q-1 dvd 1" using one by (metis dvd_triv_left)
 have d2: "rho dvd 1" using one by (metis dvd_triv_right)
 have "q-1=1" and "rho=1" using d1 d2 by simp_all
 then show ?thesis using q by arith
qed

lemma purePower_coprime:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "coprime rho s"
proof -
 let ?g="gcd rho s"
 have left: "?g dvd (q-1)*rho" by (rule dvd_mult) simp
 have right: "?g dvd q*s" by (rule dvd_mult) simp
 have total_divides: "?g dvd q*s+1" using left by (simp only: equation)
 have unit_divides: "?g dvd 1"
   by (rule iffD1[OF dvd_add_right_iff[OF right] total_divides])
 show ?thesis using unit_divides by (simp add: coprime_iff_gcd_eq_1)
qed

lemma purePower_isDirection:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "is_direction(int rho)(-int s)"
 using purePower_coprime[OF q equation] purePower_s_lt_rho[OF q equation]
 by (simp add: is_direction_def coprime_iff_gcd_eq_1)

lemma purePower_weight_identity:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "int q*(int rho-int s)=int rho+1"
proof -
 have signed: "(int q-1)*int rho=int q*int s+1"
  using arg_cong[OF equation, where f=int] q by (simp add: of_nat_diff)
 show ?thesis using signed by (simp add: algebra_simps; arith)
qed

lemma purePower_normalized_corner:
 fixes q s rho::nat
 assumes q: "2\<le>q" and equation: "(q-1)*rho=q*s+1"
 shows "(1::rat)+ of_nat q* of_nat s/ of_nat rho= of_nat q-1/ of_nat rho"
proof -
 have rho: "0<rho" by (rule purePower_rho_pos[OF q equation])
 have signed: "((of_nat q::rat)-1)* of_nat rho= of_nat q* of_nat s+1"
  using arg_cong[OF equation, where f="\<lambda>x::nat. of_nat x::rat"] q by (simp add: of_nat_diff)
 have rnz: "(of_nat rho::rat)\<noteq>0" using rho by simp
 have total: "(of_nat rho::rat)+ of_nat q* of_nat s= of_nat q* of_nat rho-1"
   using signed by (simp add: algebra_simps; linarith)
 show ?thesis by (simp only: add_divide_eq_iff[OF rnz] diff_divide_eq_iff[OF rnz] mult_1_left total)
qed

lemma primeMateExponent_coprime:
 fixes p j::nat
 assumes p: "prime p" and nondividing: "\<not>p dvd j"
 shows "coprime j p"
 using prime_imp_coprime[OF p nondividing] by (simp add: coprime_commute)

lemma pure_power_common_weight_divisibility:
 fixes a b rho::nat
 assumes rho: "0<rho"
 shows "a*rho dvd b*rho \<longleftrightarrow> a dvd b"
proof
 assume "a*rho dvd b*rho"
 then obtain k where "b*rho=(a*rho)*k" by (elim dvdE)
 then have "b*rho=(a*k)*rho" by (simp add: mult_ac)
 then have "b=a*k" using rho by simp
 then show "a dvd b" by (auto simp: dvd_def)
next
 assume "a dvd b"
 then show "a*rho dvd b*rho" by (rule mult_dvd_mono) simp
qed

lemma primeMateWeights_nonintegral:
 fixes p j rho::nat
 assumes p: "prime p" and j: "1<j" and rho: "0<rho" and nondividing: "\<not>p dvd j"
 shows "\<not>p*rho dvd j*rho \<and> \<not>j*rho dvd p*rho"
proof (intro conjI notI)
 assume "p*rho dvd j*rho"
 then have "p dvd j" by (simp only: pure_power_common_weight_divisibility[OF rho])
 then show False using nondividing by contradiction
next
 assume "j*rho dvd p*rho"
 then have divides: "j dvd p" by (simp only: pure_power_common_weight_divisibility[OF rho])
 have alternatives: "j=1 \<or> j=p" using p divides by (auto simp: prime_nat_iff)
 have "j=p" using alternatives j by arith
 then show False using nondividing by simp
qed

lemma primeMateWeight_ratio:
 fixes p j rho::nat
 assumes p: "prime p" and rho: "0<rho"
 shows "(of_nat(j*rho)::rat)/ of_nat(p*rho)= of_nat j/ of_nat p"
proof -
 have ppos: "0<p" by (rule prime_gt_0_nat[OF p])
 have rnz: "(of_nat rho::rat)\<noteq>0" using rho by simp
 show ?thesis by (simp only: of_nat_mult nonzero_mult_divide_mult_cancel_right[OF rnz])
qed

lemma primeMateWeights_nonintegral_int:
 fixes p j rho::nat
 assumes p: "prime p" and j: "1<j" and rho: "0<rho" and nondividing: "\<not>p dvd j"
 shows "\<not>int p*int rho dvd int j*int rho \<and> \<not>int j*int rho dvd int p*int rho"
 using primeMateWeights_nonintegral[OF p j rho nondividing]
 by (simp only: of_nat_mult[symmetric] int_dvd_int_iff; simp)

section \<open>Rational Leading Face\<close>

definition rationalNewtonWeight::"rat \<Rightarrow> (nat\<times>nat) \<Rightarrow> rat" where
 "rationalNewtonWeight t a=of_nat(fst a)+t*of_nat(snd a)"

lemma leadingForm_mem_iff_rational_slope:
 fixes P::"complex poly_operator" and rho sigma::int
 assumes positive: "0<rho"
 shows "a\<in>biv_support(leading_form rho sigma P) \<longleftrightarrow>
   a\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>b\<in>biv_support(pbw_symbol P).
     rationalNewtonWeight (of_int sigma/of_int rho) b\<le>
     rationalNewtonWeight (of_int sigma/of_int rho) a)"
proof -
 let ?S="biv_support(pbw_symbol P)"
 let ?t="(of_int sigma/of_int rho::rat)"
 have rho: "(0::rat)<of_int rho" using positive by simp
 have scale: "(of_int(pair_weight rho sigma x)::rat)=of_int rho*rationalNewtonWeight ?t x" for x
   using positive by (simp add: pair_weight_def rationalNewtonWeight_def algebra_simps)
 have order: "pair_weight rho sigma x\<le>pair_weight rho sigma y \<longleftrightarrow>
   rationalNewtonWeight ?t x\<le>rationalNewtonWeight ?t y" for x y
 proof -
   have cast: "pair_weight rho sigma x\<le>pair_weight rho sigma y \<longleftrightarrow>
     (of_int(pair_weight rho sigma x)::rat)\<le>of_int(pair_weight rho sigma y)" by simp
   show ?thesis by (simp only: cast scale mult_le_cancel_left_pos[OF rho])
 qed
 show ?thesis
 proof
   assume face: "a\<in>biv_support(leading_form rho sigma P)"
   have raw: "a\<in>?S" and weight: "pair_weight rho sigma a=v_degree rho sigma P"
     using face by (auto simp: leading_form_def weighted_component_support)
   have nonempty: "?S\<noteq>{}" using raw by blast
   have maximum: "v_degree rho sigma P=Max(pair_weight rho sigma ` ?S)"
     using nonempty by (simp add: v_degree_def weighted_degree_def)
   have upper: "pair_weight rho sigma b\<le>pair_weight rho sigma a" if "b\<in>?S" for b
     unfolding weight maximum by (rule Max_ge) (simp, rule imageI[OF that])
   show "a\<in>?S \<and> (\<forall>b\<in>?S. rationalNewtonWeight ?t b\<le>rationalNewtonWeight ?t a)"
     using raw upper by (simp only: order; blast)
 next
   assume maximizer: "a\<in>?S \<and> (\<forall>b\<in>?S. rationalNewtonWeight ?t b\<le>rationalNewtonWeight ?t a)"
   have raw: "a\<in>?S" using maximizer by blast
   have nonempty: "?S\<noteq>{}" using raw by blast
   have upper: "pair_weight rho sigma b\<le>pair_weight rho sigma a" if "b\<in>?S" for b
     using maximizer that by (simp only: order; blast)
   have member: "pair_weight rho sigma a\<in>pair_weight rho sigma ` ?S" by (rule imageI[OF raw])
   have maximum: "Max(pair_weight rho sigma ` ?S)=pair_weight rho sigma a"
     by (rule Max_eqI) (simp, use upper in auto, rule member)
   have weight: "pair_weight rho sigma a=v_degree rho sigma P"
     using nonempty maximum by (simp add: v_degree_def weighted_degree_def)
   show "a\<in>biv_support(leading_form rho sigma P)"
     using raw weight by (simp add: leading_form_def weighted_component_support)
 qed
qed

lemma leadingFace_exists_first_upward_tilt:
 fixes P::"complex poly_operator" and rho sigma::int
 assumes rho: "0<rho" and a: "a\<in>biv_support(leading_form rho sigma P)"
   and last: "\<And>p. p\<in>biv_support(leading_form rho sigma P) \<Longrightarrow> snd p\<le>snd a"
   and above: "\<exists>p\<in>biv_support(pbw_symbol P). snd a<snd p"
 shows "\<exists>t::rat. of_int sigma/of_int rho<t \<and>
   (\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t a) \<and>
   (\<exists>b\<in>biv_support(pbw_symbol P). snd a<snd b \<and>
     rationalNewtonWeight t b=rationalNewtonWeight t a)"
proof -
 let ?S="biv_support(pbw_symbol P)"
 let ?t="(of_int sigma/of_int rho::rat)"
 let ?w="rationalNewtonWeight ?t"
 have data: "a\<in>?S \<and> (\<forall>p\<in>?S. ?w p\<le>?w a)"
   by (rule iffD1[OF leadingForm_mem_iff_rational_slope[OF rho] a])
 have top: "?w p\<le>?w a" if "p\<in>?S" for p using data that by blast
 have endpt: "snd p\<le>snd a" if p: "p\<in>?S" and equal: "?w p=?w a" for p
 proof -
   have max: "\<forall>b\<in>?S. ?w b\<le>?w p" using top equal by simp
   have face: "p\<in>biv_support(leading_form rho sigma P)"
     by (simp only: leadingForm_mem_iff_rational_slope[OF rho]; rule conjI[OF p max])
   show ?thesis by (rule last[OF face])
 qed
 obtain delta B where positive: "0<delta"
   and bound: "\<forall>p\<in>?S. ?w p+delta*of_nat(snd p)\<le>?w a+delta*of_nat(snd a)"
   and B: "B\<in>?S" and higher: "snd a<snd B"
   and tie: "?w B+delta*of_nat(snd B)=?w a+delta*of_nat(snd a)"
   using finiteSupport_exists_first_upward_tilt[where S="?S" and y=snd and w="?w" and V="?w a" and M="snd a",
     OF finite_biv_support top endpt above] by blast
 have shift: "rationalNewtonWeight (?t+delta) p=?w p+delta*of_nat(snd p)" for p
   by (simp add: rationalNewtonWeight_def algebra_simps)
 show ?thesis by (intro exI[of _ "?t+delta"])
   (use positive bound B higher tie in \<open>simp only: shift; auto\<close>)
qed

section \<open>Finite Face Slopes\<close>

definition ggv_face_candidate_slopes::"complex poly_operator \<Rightarrow> rat set" where
 "ggv_face_candidate_slopes P=(\<lambda>(d,e). (of_nat(fst e)-of_nat(fst d))/(of_nat(snd d)-of_nat(snd e))) `
   (biv_support(pbw_symbol P) \<times> biv_support(pbw_symbol P))"

lemma ggv_face_slope_mem_candidates:
 fixes P::"complex poly_operator" and rho sigma::int
 assumes rho: "rho\<noteq>0" and face: "in_direction rho sigma P"
 shows "(of_int sigma/of_int rho::rat)\<in>ggv_face_candidate_slopes P"
proof -
 have two: "1<card(biv_support(leading_form rho sigma P))"
   using face by (simp only: in_direction_def)
 have distinct:
   "\<exists>d\<in>biv_support(leading_form rho sigma P). \<exists>e\<in>biv_support(leading_form rho sigma P). d\<noteq>e"
 proof (rule ccontr)
   assume no: "\<not>(\<exists>d\<in>biv_support(leading_form rho sigma P). \<exists>e\<in>biv_support(leading_form rho sigma P). d\<noteq>e)"
   have bound: "card(biv_support(leading_form rho sigma P))\<le>Suc 0"
     by (rule iffD2[OF card_le_Suc0_iff_eq[OF finite_biv_support]]) (use no in blast)
   have "card(biv_support(leading_form rho sigma P))\<le>1" using bound by simp
   then show False using two by arith
 qed
 obtain d e where d: "d\<in>biv_support(leading_form rho sigma P)" and e: "e\<in>biv_support(leading_form rho sigma P)" and de: "d\<noteq>e"
   using distinct by blast
 have draw: "d\<in>biv_support(pbw_symbol P)" and eraw: "e\<in>biv_support(pbw_symbol P)"
   and weight: "pair_weight rho sigma d=pair_weight rho sigma e"
   using d e by (auto simp: leading_form_def weighted_component_support)
 have y: "snd d\<noteq>snd e"
 proof
   assume same: "snd d=snd e"
   have product: "rho*(int(fst d)-int(fst e))=0"
     using weight same by (simp add: pair_weight_def algebra_simps)
   have x: "fst d=fst e" using product rho by auto
   show False using de x same by (simp add: prod_eq_iff)
 qed
 have den: "(of_nat(snd d)-of_nat(snd e)::rat)\<noteq>0" using y by simp
 have rn: "(of_int rho::rat)\<noteq>0" using rho by simp
 have integral: "rho*(int(fst d)-int(fst e))+sigma*(int(snd d)-int(snd e))=0"
   using weight by (simp add: pair_weight_def algebra_simps)
 have cast: "(of_int(rho*(int(fst d)-int(fst e))+sigma*(int(snd d)-int(snd e)))::rat)=0"
   using integral by simp
 have rational:
   "(of_int rho::rat)*(of_nat(fst d)-of_nat(fst e))+of_int sigma*(of_nat(snd d)-of_nat(snd e))=0"
   using cast by simp
 have ratio:
   "(of_nat(fst e)-of_nat(fst d))/(of_nat(snd d)-of_nat(snd e))=(of_int sigma/of_int rho::rat)"
   using rational den rn by (simp add: field_simps algebra_simps; linarith)
 have member: "(d,e)\<in>biv_support(pbw_symbol P)\<times>biv_support(pbw_symbol P)" using draw eraw by simp
 have image:
   "(\<lambda>(d,e). (of_nat(fst e)-of_nat(fst d))/(of_nat(snd d)-of_nat(snd e))) (d,e)\<in>ggv_face_candidate_slopes P"
   unfolding ggv_face_candidate_slopes_def by (rule imageI[OF member])
 show ?thesis using image ratio by simp
qed

lemma ggv_negative_face_slopes_finite:
 fixes P::"complex poly_operator"
 shows "finite {t::rat. \<exists>rho sigma::int. 0<rho \<and> sigma<0 \<and> in_direction rho sigma P \<and> t=of_int sigma/of_int rho}"
proof -
 have finite: "finite(ggv_face_candidate_slopes P)" by (simp add: ggv_face_candidate_slopes_def)
 have subset:
   "{t::rat. \<exists>rho sigma::int. 0<rho \<and> sigma<0 \<and> in_direction rho sigma P \<and> t=of_int sigma/of_int rho}\<subseteq>ggv_face_candidate_slopes P"
   using ggv_face_slope_mem_candidates by auto
 show ?thesis by (rule finite_subset[OF subset finite])
qed

lemma ggv_primitive_negative_normal_unique:
 fixes rho sigma rho' sigma'::int
 assumes direction: "is_direction rho sigma" and direction': "is_direction rho' sigma'"
   and rho: "0<rho" and rho': "0<rho'"
   and slope: "(of_int sigma/of_int rho::rat)=of_int sigma'/of_int rho'"
 shows "rho=rho' \<and> sigma=sigma'"
proof -
 have rn: "(of_int rho::rat)\<noteq>0" and rn': "(of_int rho'::rat)\<noteq>0" using rho rho' by simp_all
 have cross_rat: "(of_int sigma*of_int rho'::rat)=of_int sigma'*of_int rho"
   using slope rn rn' by (simp add: field_simps)
 have cross: "sigma*rho'=sigma'*rho" using cross_rat
   by (simp only: of_int_mult[symmetric] of_int_eq_iff)
 have primitive: "coprime rho sigma"
 proof -
  have natural_gcd: "gcd(nat(abs rho))(nat(abs sigma))=1"
   using direction unfolding is_direction_def by blast
  have integer_gcd: "gcd rho sigma=1" using natural_gcd by (simp only: gcd_int_def; simp)
  show ?thesis using integer_gcd by (simp only: coprime_iff_gcd_eq_1)
 qed
 have primitive': "coprime rho' sigma'"
 proof -
  have natural_gcd: "gcd(nat(abs rho'))(nat(abs sigma'))=1"
   using direction' unfolding is_direction_def by blast
  have integer_gcd: "gcd rho' sigma'=1" using natural_gcd by (simp only: gcd_int_def; simp)
  show ?thesis using integer_gcd by (simp only: coprime_iff_gcd_eq_1)
 qed
 have mult_div: "rho dvd sigma*rho'" by (simp only: cross; rule dvd_triv_right)
 have mult_div': "rho' dvd sigma'*rho" by (simp only: cross[symmetric]; rule dvd_triv_right)
 have divides: "rho dvd rho'" using mult_div primitive by (simp add: coprime_dvd_mult_right_iff)
 have divides': "rho' dvd rho" using mult_div' primitive' by (simp add: coprime_dvd_mult_right_iff)
 have first: "rho=rho'"
   by (rule zdvd_antisym_nonneg[OF less_imp_le[OF rho] less_imp_le[OF rho'] divides divides'])
 have second: "sigma=sigma'" using cross first rho' by simp
 show ?thesis using first second by blast
qed

lemma ggv_negative_primitive_face_directions_finite:
 fixes P::"complex poly_operator"
 shows "finite {v::int\<times>int. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) P}"
proof -
 let ?S="{v::int\<times>int. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) P}"
 let ?slope="\<lambda>v::int\<times>int. (of_int(snd v)/of_int(fst v)::rat)"
 have subset:
   "?slope ` ?S\<subseteq>{t::rat. \<exists>rho sigma::int. 0<rho \<and> sigma<0 \<and> in_direction rho sigma P \<and> t=of_int sigma/of_int rho}"
   by auto
 have image: "finite(?slope ` ?S)"
   by (rule finite_subset[OF subset ggv_negative_face_slopes_finite])
 have injective: "inj_on ?slope ?S"
 proof (rule inj_onI)
   fix v w assume v: "v\<in>?S" and w: "w\<in>?S" and eq: "?slope v=?slope w"
   have direction: "is_direction (fst v)(snd v)" and direction': "is_direction (fst w)(snd w)"
     and rho: "0<fst v" and rho': "0<fst w" using v w by auto
   have "fst v=fst w \<and> snd v=snd w"
     by (rule ggv_primitive_negative_normal_unique[OF direction direction' rho rho' eq])
   then show "v=w" by (simp add: prod_eq_iff)
 qed
 show ?thesis using image by (simp only: finite_image_iff[OF injective])
qed

section \<open>Ordered Face Directions\<close>

definition ggv_negative_primitive_directions::"complex poly_operator \<Rightarrow> (int\<times>int) set" where
 "ggv_negative_primitive_directions P={v. is_direction (fst v)(snd v) \<and> 0<fst v \<and> snd v<0 \<and> in_direction (fst v)(snd v) P}"
definition ggv_negative_primitive_slopes::"complex poly_operator \<Rightarrow> rat set" where
 "ggv_negative_primitive_slopes P=(\<lambda>v. of_int(snd v)/of_int(fst v)) ` ggv_negative_primitive_directions P"
definition ggv_ordered_negative_face_slopes::"complex poly_operator \<Rightarrow> rat list" where
 "ggv_ordered_negative_face_slopes P=sorted_list_of_set(ggv_negative_primitive_slopes P)"

lemma finite_negative_primitive_slopes:
 "finite(ggv_negative_primitive_slopes P)"
 unfolding ggv_negative_primitive_slopes_def ggv_negative_primitive_directions_def
 by (rule finite_imageI[OF ggv_negative_primitive_face_directions_finite])

lemma ggv_ordered_negative_slopes_strict:
 "sorted_wrt (<) (ggv_ordered_negative_face_slopes P)"
 by (simp add: ggv_ordered_negative_face_slopes_def strict_sorted_iff)

lemma mem_ggvOrderedNegativeFaceSlopes_iff:
 "t\<in>set(ggv_ordered_negative_face_slopes P) \<longleftrightarrow>
   (\<exists>v\<in>ggv_negative_primitive_directions P. t=of_int(snd v)/of_int(fst v))"
proof -
 have sets: "set(ggv_ordered_negative_face_slopes P)=ggv_negative_primitive_slopes P"
  unfolding ggv_ordered_negative_face_slopes_def
  by (rule set_sorted_list_of_set[OF finite_negative_primitive_slopes])
 show ?thesis by (simp only: sets ggv_negative_primitive_slopes_def image_iff)
qed

lemma ggv_ordered_negative_slope_bounds:
 fixes t::rat
 assumes entry: "t\<in>set(ggv_ordered_negative_face_slopes P)"
 shows "-1<t \<and> t<0"
proof -
 obtain v where v: "v\<in>ggv_negative_primitive_directions P"
   and ratio: "t=of_int(snd v)/of_int(fst v)"
   using entry by (simp only: mem_ggvOrderedNegativeFaceSlopes_iff; blast)
 have rho: "0<fst v" and sigma: "snd v<0" and sum: "0<fst v+snd v"
   using v by (auto simp: ggv_negative_primitive_directions_def is_direction_def)
 have rp: "(0::rat)<of_int(fst v)" using rho by simp
 have sp: "(of_int(snd v)::rat)<0" using sigma by simp
 have positive_sum: "(0::rat)<of_int(fst v)+of_int(snd v)" using sum by simp
 show ?thesis using rp sp positive_sum by (simp add: ratio less_divide_eq divide_less_eq; linarith)
qed

end
