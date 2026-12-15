theory Polynomial_Cut_Companion
  imports Polynomial_Ramified_Lift Weyl_Symbol_Contractions
    "HOL-Computational_Algebra.Fundamental_Theorem_Algebra" GGV_Companion_Theory
    Ramified_Cut_History Polynomial_Cut_Recovery
begin

text \<open>Cut corner normalized coordinates, polynomial cut mate alignment, adjacent slopes,
companion cut grades, cut translation, and horizontal corner full roots.\<close>

section \<open>Cut Corner Normalized Coordinates\<close>

lemma normalized_cut_corner_coordinates:
 fixes P::"complex poly_operator" and rho sigma::int and u v m d h::nat
 assumes rho: "0<rho" and d: "0<d"
 and point: "(u,v)\<in>biv_support(leading_form rho sigma P)"
 and corner: "((of_nat u+((of_nat v::rat)- of_nat m) * of_int sigma/ of_int rho)/ of_nat d=
   of_nat h-1/ of_int rho) \<and> (of_nat m::rat)/ of_nat d= of_nat h"
 shows "m=d*h \<and> v_degree rho sigma P-sigma*int m=int d*(int h*rho-1)"
proof -
 have dr: "(of_nat d::rat)\<noteq>0" and rr: "(of_int rho::rat)\<noteq>0" using d rho by simp_all
 have mr: "(of_nat m::rat)= of_nat d * of_nat h"
   using corner dr by (simp add: nonzero_divide_eq_eq mult.commute)
 have m: "m=d*h" using mr by (simp only: of_nat_mult [symmetric] of_nat_eq_iff)
 have multiplied: "(of_int rho::rat)* of_nat d+
   (of_int rho*(of_int rho* of_nat u)+ of_int rho*(of_int sigma* of_nat v))=
   of_int rho*(of_int sigma* of_nat m)+ of_int rho*(of_int rho*(of_nat d* of_nat h))"
   using conjunct1[OF corner] dr rr by (simp add: field_simps algebra_simps)
 have product_equality: "(of_int rho::rat)*((of_nat u::rat)* of_int rho+(of_nat v- of_nat m)* of_int sigma)=
   of_int rho*(of_nat d*(of_nat h* of_int rho-1))"
   using multiplied by (simp only: algebra_simps; linarith)
 have first: "(of_nat u::rat) * of_int rho+(of_nat v- of_nat m) * of_int sigma=
   of_nat d*(of_nat h * of_int rho-1)"
   using product_equality by (simp only: mult_left_cancel[OF rr])
 have integer: "int u*rho+(int v-int m)*sigma=int d*(int h*rho-1)"
 proof -
   have "(of_int(int u*rho+(int v-int m)*sigma)::rat)= of_int(int d*(int h*rho-1))"
     using first by (simp only: of_int_add of_int_diff of_int_mult of_int_of_nat_eq of_int_1)
   then show ?thesis by (simp only: of_int_eq_iff)
 qed
 have point_weight: "pair_weight rho sigma (u,v)=v_degree rho sigma P"
   by (rule conjunct2[OF polynomialFace_point_source_data[OF point]])
 have weight: "rho*int u+sigma*int v=v_degree rho sigma P"
   using point_weight by (simp only: pair_weight_def fst_conv snd_conv mult.commute)
 have normalized_integer: "rho*int u+sigma*int v-sigma*int m=int d*(int h*rho-1)"
   using integer by (simp only: algebra_simps; linarith)
 have degree_coordinate: "v_degree rho sigma P-sigma*int m=int d*(int h*rho-1)"
   using normalized_integer weight by linarith
 show ?thesis by (rule conjI[OF m degree_coordinate])
qed

lemma normalized_maxRoot_cut_endpoint:
 fixes P::"complex poly_operator" and rho sigma::int and l u v d h::nat and c::complex
 assumes rho: "0<rho" and index: "int l=rho" and d: "0<d"
 and point: "(u,v)\<in>biv_support(leading_form rho sigma P)"
 and root: "rootMultiplicity c (cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P)"
 and corner: "((of_nat u+((of_nat v::rat)- of_nat(max_root_mult(cut_poly rho sigma P))) * of_int sigma/ of_int rho)/ of_nat d=
   of_nat h-1/ of_int rho) \<and> (of_nat(max_root_mult(cut_poly rho sigma P))::rat)/ of_nat d= of_nat h"
 shows "((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*
   int(rootMultiplicity c (cut_poly rho sigma P)),rootMultiplicity c (cut_poly rho sigma P))=
   (int d*(int h*int l-1),d*h)"
proof -
 have coordinates: "max_root_mult(cut_poly rho sigma P)=d*h \<and>
   v_degree rho sigma P-sigma*int(max_root_mult(cut_poly rho sigma P))=int d*(int h*rho-1)"
   by (rule normalized_cut_corner_coordinates[OF rho d point corner])
 have quotient: "int l div rho=1" using index rho by simp
 have exponent: "ramified_cut_exponent l rho sigma=sigma"
   by (simp only: ramified_cut_exponent_def quotient mult_1_left)
 have order: "rootMultiplicity c (cut_poly rho sigma P)=d*h"
   using conjunct1[OF coordinates] by (simp only: root)
 have unscaled_coordinate: "v_degree rho sigma P-sigma*int(rootMultiplicity c (cut_poly rho sigma P))=
   int d*(int h*int l-1)"
   using conjunct2[OF coordinates] by (simp only: root index)
 have first_coordinate: "(int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*
   int(rootMultiplicity c (cut_poly rho sigma P))=int d*(int h*int l-1)"
   using unscaled_coordinate by (simp only: quotient mult_1_left exponent)
 show ?thesis
   by (rule arg_cong2[where f=Pair, OF first_coordinate order])
qed

section \<open>Polynomial Cut Mate Alignment\<close>

lemma cutPoly_ne_zero_of_InDir:
  assumes rho: "0<rho" and face: "in_direction rho sigma P"
  shows "cut_poly rho sigma P\<noteq>0"
proof -
  have nonempty: "biv_support (leading_form rho sigma P)\<noteq>{}"
    using face by (auto simp: in_direction_def)
  then obtain u where u: "u\<in>biv_support (leading_form rho sigma P)" by blast
  have weight: "pair_weight rho sigma (fst u,snd u)=v_degree rho sigma P"
    using polynomialFace_point_source_data[of "fst u" "snd u" rho sigma P] u
      by (simp add: prod.collapse)
  have coefficient: "biv_coeff (leading_form rho sigma P) (fst u) (snd u)\<noteq>0"
    using u by (simp add: biv_support_def)
  have "coeff (cut_poly rho sigma P) (snd u)\<noteq>0"
    using coefficient by (simp only: cutPoly_coeff_at_face_point[OF rho weight]) auto
  then show ?thesis by auto
qed

lemma cutPoly_degree_pos_of_InDir:
  assumes rho: "0<rho" and face: "in_direction rho sigma P"
  shows "0<degree (cut_poly rho sigma P)"
proof -
  let ?S = "biv_support (leading_form rho sigma P)"
  have card: "\<not>card ?S\<le>Suc 0" using face by (simp add: in_direction_def)
  have distinct: "\<exists>u\<in>?S. \<exists>v\<in>?S. u\<noteq>v"
    using card card_le_Suc0_iff_eq[where A="?S", OF finite_biv_support] by blast
  then obtain u v where u: "u\<in>?S" and v: "v\<in>?S" and different: "u\<noteq>v" by blast
  have uw: "pair_weight rho sigma (fst u,snd u)=v_degree rho sigma P"
    and vw: "pair_weight rho sigma (fst v,snd v)=v_degree rho sigma P"
  proof -
    have up: "(fst u,snd u)\<in>?S" using u by simp
    have vp: "(fst v,snd v)\<in>?S" using v by simp
    show "pair_weight rho sigma (fst u,snd u)=v_degree rho sigma P"
      using polynomialFace_point_source_data[OF up] by blast
    show "pair_weight rho sigma (fst v,snd v)=v_degree rho sigma P"
      using polynomialFace_point_source_data[OF vp] by blast
  qed
  have orders: "snd u\<noteq>snd v"
  proof
    assume equal: "snd u=snd v"
    have product: "int(fst u)*rho=int(fst v)*rho" using uw vw equal
      by (simp only: pair_weight_def fst_conv snd_conv; linarith)
    have first: "fst u=fst v" using product rho by simp
    show False using different equal first by (simp add: prod_eq_iff)
  qed
  have cu: "coeff (cut_poly rho sigma P) (snd u)\<noteq>0"
    and cv: "coeff (cut_poly rho sigma P) (snd v)\<noteq>0"
    using u v by (simp_all add: cutPoly_coeff_at_face_point[OF rho uw]
      cutPoly_coeff_at_face_point[OF rho vw] biv_support_def)
  have ub: "snd u\<le>degree (cut_poly rho sigma P)" by (rule le_degree[OF cu])
  have vb: "snd v\<le>degree (cut_poly rho sigma P)" by (rule le_degree[OF cv])
  show ?thesis using orders ub vb by arith
qed

lemma cutPoly_exists_maxRoot_of_InDir:
  fixes P :: "complex poly_operator"
  assumes rho: "0<rho" and face: "in_direction rho sigma P"
  shows "\<exists>c. poly (cut_poly rho sigma P) c=0 \<and>
    rootMultiplicity c (cut_poly rho sigma P)=max_root_mult (cut_poly rho sigma P)"
proof -
  let ?p = "cut_poly rho sigma P"
  let ?R = "set_mset (proots ?p)"
  let ?W = "(\<lambda>c. count (proots ?p) c) ` ?R"
  have positive: "0<degree ?p" by (rule cutPoly_degree_pos_of_InDir[OF rho face])
  have nonzero: "?p\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho face])
  have rootSize: "0<size(proots ?p)" using positive by (simp only: size_proots_complex)
  have roots: "?R\<noteq>{}" using rootSize by auto
  have fin: "finite ?W" by simp
  have weights: "?W\<noteq>{}" using roots by simp
  have member: "Max ?W\<in>?W" by (rule Max_in[OF fin weights])
  then obtain c where c: "c\<in>?R" and maximum: "Max ?W=count (proots ?p) c" by auto
  have count: "0<count (proots ?p) c" using c by simp
  have maxnonnegative: "0\<le>Max ?W" by simp
  have max: "max_root_mult ?p=count (proots ?p) c"
    by (simp add: max_root_mult_def Max_insert[OF fin weights] maximum)
  have root: "poly ?p c=0" using c nonzero by simp
  show ?thesis using root max by (auto simp: rootMultiplicity_eq_count_proots)
qed

lemma polynomial_ramified_lift_top_face:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and rho: "0<rho" and divides: "rho dvd int l"
  shows "ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)=cut_poly rho sigma P"
proof -
  have index: "rho*(int l div rho)=int l" using divides
    by (simp add: dvd_mult_div_cancel mult.commute)
  have weight: "ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)=
    rho*((int l div rho)*v_degree rho sigma P)"
    by (simp only: polynomial_ramified_lift_weight_degree[OF l P] mult.assoc[symmetric] index)
  have bounds: "\<forall>p\<in>ramified_pbw_support l (polynomial_ramified_lift l P).
    ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)"
    using ramified_weight_deg_upper by blast
  show ?thesis using ramified_top_face_polynomial_eq_cut_face[
      OF l polynomial_ramified_lift_carrier rho divides weight bounds]
    by (simp only: polynomialRamifiedFace_eq_cutPoly[OF l P rho divides])
qed

lemma polynomial_exact_pair_cut_root_ratio:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and rho: "0<rho" and positive: "0<rho+sigma" and divides: "rho dvd int l"
    and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
    and bracket: "op_comp Q P-op_comp P Q=id"
    and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
  shows "nat(v_degree rho sigma Q)*rootMultiplicity c (cut_poly rho sigma P)=
    nat(v_degree rho sigma P)*rootMultiplicity c (cut_poly rho sigma Q)"
proof -
  let ?LP = "polynomial_ramified_lift l P"
  let ?LQ = "polynomial_ramified_lift l Q"
  have Pzero: "P\<noteq>0" and Qzero: "Q\<noteq>0" using Ppos Qpos by auto
  have LPzero: "?LP\<noteq>0" and LQzero: "?LQ\<noteq>0"
    using polynomial_ramified_lift_injective[OF l P, where Q=0]
      polynomial_ramified_lift_injective[OF l Q, where Q=0] Pzero Qzero
    by (auto simp: weyl_algebra_def)
  have exact: "laurent_comp ?LQ ?LP-laurent_comp ?LP ?LQ=id"
    by (rule polynomial_ramified_lift_bracket_one[OF l P Q bracket])
  have LPpos: "0<ramified_weight_deg l rho sigma ?LP" and LQpos:
    "0<ramified_weight_deg l rho sigma ?LQ"
    by (simp_all add: polynomial_ramified_lift_weight_degree[OF l P]
      polynomial_ramified_lift_weight_degree[OF l Q] l Ppos Qpos)
  have gap: "0<v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma)" using threshold by arith
  have multiplied: "0<int l*(v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma))"
    using l gap by (intro mult_pos_pos) auto
  have gap_lift:
    "0<ramified_weight_deg l rho sigma ?LQ+ramified_weight_deg l rho sigma ?LP-int l*(rho+sigma)"
    using multiplied by (simp add: polynomial_ramified_lift_weight_degree[OF l P]
      polynomial_ramified_lift_weight_degree[OF l Q] algebra_simps)
  have ratio: "nat(ramified_weight_deg l rho sigma ?LP)*rootMultiplicity c (ramified_top_face_polynomial l rho sigma ?LQ)=
    nat(ramified_weight_deg l rho sigma ?LQ)*rootMultiplicity c (ramified_top_face_polynomial l rho sigma ?LP)"
    by (rule ramified_exact_pair_top_face_rootMultiplicity_ratio[
      OF l rho positive polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier LQzero LPzero exact LQpos LPpos gap_lift])
  have multiplied_ratio: "l*(nat(v_degree rho sigma P)*rootMultiplicity c (cut_poly rho sigma Q))=
    l*(nat(v_degree rho sigma Q)*rootMultiplicity c (cut_poly rho sigma P))"
    using ratio by (simp add: polynomial_ramified_lift_weight_degree[OF l P]
      polynomial_ramified_lift_weight_degree[OF l Q] polynomial_ramified_lift_top_face[OF l P rho divides]
      polynomial_ramified_lift_top_face[OF l Q rho divides] nat_mult_distrib mult.assoc)
  show ?thesis using multiplied_ratio l by simp
qed

lemma exactPair_maxRoot_cut_mate_oldFace_endpoints:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
    and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
    and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
    and bracket: "op_comp Q P-op_comp P Q=id"
    and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
  defines "rP\<equiv>(int l div rho)*v_degree rho sigma P"
    and "rQ\<equiv>(int l div rho)*v_degree rho sigma Q"
    and "k\<equiv>ramified_cut_exponent l rho sigma"
    and "M\<equiv>max_root_mult (cut_poly rho sigma P)"
  shows "\<exists>c. poly (cut_poly rho sigma P) c=0 \<and>
    rootMultiplicity c (cut_poly rho sigma P)=M \<and>
    poly (cut_poly rho sigma Q) c=0 \<and>
    nat(v_degree rho sigma Q)*M=nat(v_degree rho sigma P)*rootMultiplicity c (cut_poly rho sigma Q) \<and>
    (rP-k*int M,M)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)) \<and>
    (rQ-k*int(rootMultiplicity c (cut_poly rho sigma Q)),rootMultiplicity c (cut_poly rho sigma Q))
      \<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q)) \<and>
    laurent_comp (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q))
      (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P))-
    laurent_comp (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P))
      (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q))=id"
proof -
  have positive: "0<rho+sigma" using direction by (simp add: is_direction_def)
  obtain c where rootP: "poly (cut_poly rho sigma P) c=0"
    and max: "rootMultiplicity c (cut_poly rho sigma P)=M"
    using cutPoly_exists_maxRoot_of_InDir[OF rho Pface] by (auto simp only: M_def)
  have ratio:
    "nat(v_degree rho sigma Q)*M=nat(v_degree rho sigma P)*rootMultiplicity c (cut_poly rho sigma Q)"
    using polynomial_exact_pair_cut_root_ratio[OF l P Q rho positive divides Ppos Qpos bracket threshold, where c=c]
    by (simp only: max)
  have Pnonzero: "cut_poly rho sigma P\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho Pface])
  have Qnonzero: "cut_poly rho sigma Q\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho Qface])
  have multP: "0<M" using rootP Pnonzero max by (auto simp: rootMultiplicity_def order_root)
  have product: "0<nat(v_degree rho sigma Q)*M" using Qpos multP by simp
  have multQ: "0<rootMultiplicity c (cut_poly rho sigma Q)" using product ratio
    by (cases "rootMultiplicity c (cut_poly rho sigma Q)") auto
  have rootQ: "poly (cut_poly rho sigma Q) c=0" using multQ Qnonzero
    by (auto simp: rootMultiplicity_def order_root)
  have Pnonempty: "biv_support (leading_form rho sigma P)\<noteq>{}"
    and Qnonempty: "biv_support (leading_form rho sigma Q)\<noteq>{}"
    using Pface Qface by (auto simp: in_direction_def)
  obtain p where p: "p\<in>biv_support (leading_form rho sigma P)" using Pnonempty by blast
  obtain q where q: "q\<in>biv_support (leading_form rho sigma Q)" using Qnonempty by blast
  have pface: "(fst p,snd p)\<in>biv_support (leading_form rho sigma P)" using p by simp
  have qface: "(fst q,snd q)\<in>biv_support (leading_form rho sigma Q)" using q by simp
  have selectedP:
    "(rP-k*int M,M)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P))"
    using polynomialRamifiedCut_root_start_on_old_face[OF l P rho divides positive pface, where c=c]
    by (auto simp only: rP_def k_def max)
  have selectedQ: "(rQ-k*int(rootMultiplicity c (cut_poly rho sigma Q)),rootMultiplicity c (cut_poly rho sigma Q))
      \<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q))"
    using polynomialRamifiedCut_root_start_on_old_face[OF l Q rho divides positive qface, where c=c]
    by (auto simp only: rQ_def k_def)
  have exact: "laurent_comp (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q))
      (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P))-
    laurent_comp (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P))
      (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q))=id"
    by (rule ramified_cut_aut_exact_pair[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier
      polynomial_ramified_lift_bracket_one[OF l P Q bracket]])
  show ?thesis using rootP max rootQ ratio selectedP selectedQ exact by blast
qed

section \<open>Finite Support Adjacent Slope\<close>

lemma finiteSupport_exists_adjacent_rational_slope:
  fixes S :: "(int\<times>nat) set" and w :: "int\<times>nat \<Rightarrow> int" and V :: int and M :: nat
  assumes finite: "finite S" and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> w p=V \<Longrightarrow> M\<le>snd p"
    and below: "\<exists>p\<in>S. snd p<M"
  shows "\<exists>t::rat. 0<t \<and>
    (\<forall>p\<in>S. of_int(w p)-t*of_nat(snd p)\<le>of_int V-t*of_nat M) \<and>
    (\<exists>B\<in>S. snd B<M \<and> of_int(w B)-t*of_nat(snd B)=of_int V-t*of_nat M)"
proof -
  let ?L = "{p\<in>S. snd p<M}"
  let ?gap = "\<lambda>p. (of_int V-of_int(w p))/(of_nat M-of_nat(snd p))::rat"
  let ?values = "?gap ` ?L"
  have Lfinite: "finite ?L" using finite by simp
  have Lnonempty: "?L\<noteq>{}" using below by blast
  have fin: "finite ?values" using Lfinite by simp
  have nonempty: "?values\<noteq>{}" using Lnonempty by simp
  let ?t = "Min ?values"
  obtain B where B: "B\<in>?L" and selected: "?gap B=?t"
    using Min_in[OF fin nonempty] by auto
  have gap_positive: "\<And>p. p\<in>?L \<Longrightarrow> 0<?gap p"
  proof -
    fix p assume p: "p\<in>?L"
    have member: "p\<in>S" and order: "snd p<M" using p by auto
    have strict: "w p<V" using top[OF member] first[OF member] order by arith
    have numerator: "(0::rat)<of_int V-of_int(w p)" using strict by simp
    have denominator: "(0::rat)<of_nat M-of_nat(snd p)" using order by simp
    show "0<?gap p" by (rule divide_pos_pos[OF numerator denominator])
  qed
  have positive: "0<?t" using gap_positive[OF B] selected by simp
  have bounded: "\<forall>p\<in>S. of_int(w p)-?t*of_nat(snd p)\<le>of_int V-?t*of_nat M"
  proof (intro ballI)
    fix p assume member: "p\<in>S"
    show "of_int(w p)-?t*of_nat(snd p)\<le>of_int V-?t*of_nat M"
    proof (cases "snd p<M")
      case True
      have gap_member: "?gap p\<in>?values" using member True by auto
      have minimum: "?t\<le>?gap p" by (rule Min_le[OF fin gap_member])
      have denominator: "(0::rat)<of_nat M-of_nat(snd p)" using True by simp
      have product: "?t*(of_nat M-of_nat(snd p))\<le>of_int V-of_int(w p)"
        using minimum denominator by (simp only: le_divide_eq; auto)
      show ?thesis using product by (simp only: right_diff_distrib; linarith)
    next
      case False
      have order: "(of_nat M::rat)\<le>of_nat(snd p)" using False by simp
      have weight: "(of_int(w p)::rat)\<le>of_int V" using top[OF member] by simp
      have product: "?t*of_nat M\<le>?t*of_nat(snd p)"
        by (rule mult_left_mono[OF order]) (use positive in arith)
      show ?thesis using weight product by linarith
    qed
  qed
  have Bmember: "B\<in>S" and Border: "snd B<M" using B by auto
  have denominator: "(of_nat M-of_nat(snd B)::rat)\<noteq>0" using Border by simp
  have product: "of_int V-of_int(w B)=?t*(of_nat M-of_nat(snd B))"
    using selected denominator by (simp add: nonzero_divide_eq_eq)
  have tie: "of_int(w B)-?t*of_nat(snd B)=of_int V-?t*of_nat M"
    using product by (simp only: right_diff_distrib; linarith)
  show ?thesis using positive bounded Bmember Border tie by blast
qed

lemma finiteSupport_tilted_face_order_le_old_start:
  fixes S :: "(int\<times>nat) set" and w :: "int\<times>nat \<Rightarrow> int" and V :: int and M :: nat and t :: rat
  assumes positive: "0<t" and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
    and member: "p\<in>S"
    and tie: "of_int(w p)-t*of_nat(snd p)=of_int V-t*of_nat M"
  shows "snd p\<le>M"
proof (rule ccontr)
  assume bad: "\<not>snd p\<le>M"
  have order: "(of_nat M::rat)<of_nat(snd p)" using bad by simp
  have product: "t*of_nat M<t*of_nat(snd p)" by (rule mult_strict_left_mono[OF order positive])
  have weight: "(of_int(w p)::rat)\<le>of_int V" using top[OF member] by simp
  show False using product tie weight by linarith
qed

lemma finiteSupport_before_first_slope_bound:
  fixes S :: "(int\<times>nat) set" and w :: "int\<times>nat \<Rightarrow> int" and V :: int and M :: nat and t tFirst :: rat
  assumes positive: "0\<le>t" and before: "t\<le>tFirst"
    and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(w p)-tFirst*of_nat(snd p)\<le>of_int V-tFirst*of_nat M"
  shows "\<forall>p\<in>S. of_int(w p)-t*of_nat(snd p)\<le>of_int V-t*of_nat M"
proof (intro ballI)
  fix p assume p: "p\<in>S"
  have weight: "(of_int(w p)::rat)\<le>of_int V" using top[OF p] by simp
  show "of_int(w p)-t*of_nat(snd p)\<le>of_int V-t*of_nat M"
  proof (cases "snd p\<le>M")
    case True
    have nonnegative: "(0::rat)\<le>of_nat M-of_nat(snd p)" using True by simp
    have gap: "0\<le>(tFirst-t)*(of_nat M-of_nat(snd p))"
      by (rule mult_nonneg_nonneg) (use before nonnegative in auto)
    have expanded: "0\<le>tFirst*of_nat M-tFirst*of_nat(snd p)-t*of_nat M+t*of_nat(snd p)"
      using gap by (simp add: algebra_simps)
    show ?thesis using first[OF p] expanded by linarith
  next
    case False
    have order: "(of_nat M::rat)\<le>of_nat(snd p)" using False by simp
    have product: "t*of_nat M\<le>t*of_nat(snd p)" by (rule mult_left_mono[OF order positive])
    show ?thesis using weight product by linarith
  qed
qed

lemma finiteSupport_before_first_slope_old_endpoint:
  fixes S :: "(int\<times>nat) set" and w :: "int\<times>nat \<Rightarrow> int" and V :: int and M :: nat and t tFirst :: rat
  assumes positive: "0<t" and before: "t<tFirst"
    and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(w p)-tFirst*of_nat(snd p)\<le>of_int V-tFirst*of_nat M"
    and member: "p\<in>S"
    and tie: "of_int(w p)-t*of_nat(snd p)=of_int V-t*of_nat M"
  shows "snd p=M \<and> w p=V"
proof -
  have order: "snd p\<le>M"
    by (rule finiteSupport_tilted_face_order_le_old_start[where S=S and w=w and V=V and M=M and t=t and p=p, OF positive top member tie])
  have equal: "snd p=M"
  proof (rule ccontr)
    assume different: "snd p\<noteq>M"
    have strict: "(of_nat(snd p)::rat)<of_nat M" using order different by simp
    have denominator: "(0::rat)<of_nat M-of_nat(snd p)" using strict by arith
    have product: "t*(of_nat M-of_nat(snd p))<tFirst*(of_nat M-of_nat(snd p))"
      by (rule mult_strict_right_mono[OF before denominator])
    have expanded: "t*of_nat M-t*of_nat(snd p)<tFirst*of_nat M-tFirst*of_nat(snd p)"
      using product by (simp only: right_diff_distrib)
    show False using expanded tie first[OF member] by linarith
  qed
  have weight: "(of_int(w p)::rat)=of_int V" using tie equal by simp
  show ?thesis using equal weight by simp
qed

lemma finiteSupport_first_slope_lt_of_later_exceedance:
  fixes S :: "(int\<times>nat) set" and w :: "int\<times>nat \<Rightarrow> int" and V :: int and M :: nat
    and tFirst tLater :: rat
  assumes later: "0<tLater" and top: "\<And>p. p\<in>S \<Longrightarrow> w p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(w p)-tFirst*of_nat(snd p)\<le>of_int V-tFirst*of_nat M"
    and member: "B\<in>S"
    and exceeds: "of_int V-tLater*of_nat M<of_int(w B)-tLater*of_nat(snd B)"
  shows "tFirst<tLater"
proof -
  have weight: "(of_int(w B)::rat)\<le>of_int V" using top[OF member] by simp
  have order: "snd B<M"
  proof (rule ccontr)
    assume bad: "\<not>snd B<M"
    have order: "(of_nat M::rat)\<le>of_nat(snd B)" using bad by simp
    have product: "tLater*of_nat M\<le>tLater*of_nat(snd B)"
      by (rule mult_left_mono[OF order]) (use later in arith)
    show False using product weight exceeds by linarith
  qed
  have denominator: "(0::rat)<of_nat M-of_nat(snd B)" using order by simp
  show ?thesis
  proof (rule ccontr)
    assume bad: "\<not>tFirst<tLater"
    have product: "tLater*(of_nat M-of_nat(snd B))\<le>tFirst*(of_nat M-of_nat(snd B))"
      by (rule mult_right_mono) (use bad denominator in auto)
    have expanded: "tLater*of_nat M-tLater*of_nat(snd B)\<le>tFirst*of_nat M-tFirst*of_nat(snd B)"
      using product by (simp only: right_diff_distrib)
    show False using expanded exceeds first[OF member] by linarith
  qed
qed

lemma ramifiedSupport_before_first_slope_singleton:
  fixes S :: "(int\<times>nat) set" and t tFirst :: rat
  assumes rho: "0<rho" and Eweight: "ramified_weight l rho sigma E=V"
    and positive: "0<t" and before: "t<tFirst"
    and top: "\<And>p. p\<in>S \<Longrightarrow> ramified_weight l rho sigma p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(ramified_weight l rho sigma p)-tFirst*of_nat(snd p)\<le>
      of_int V-tFirst*of_nat(snd E)"
    and member: "p\<in>S"
    and tie: "of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)=of_int V-t*of_nat(snd E)"
  shows "p=E"
proof -
  have order: "snd p=snd E" and weight: "ramified_weight l rho sigma p=V"
    using finiteSupport_before_first_slope_old_endpoint[OF positive before top first member tie]
      by auto
  have product: "rho*fst p=rho*fst E" using weight Eweight order
    by (simp only: ramified_weight_def; linarith)
  have first_coordinate: "fst p=fst E" using product rho by simp
  show ?thesis using first_coordinate order by (simp add: prod_eq_iff)
qed

section \<open>Polynomial Companion Cut Grade\<close>

lemma native_preliminary_actual_operator:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput"
 and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> T\<noteq>0 \<and>
 v_degree rho sigma T=rho+sigma \<and> weighted_homogeneous rho sigma (rho+sigma)(pbw_symbol T) \<and>
 v_degree rho sigma (op_comp P T-op_comp T P)=v_degree rho sigma P \<and>
 leading_form rho sigma (op_comp P T-op_comp T P)=leading_form rho sigma P"
proof -
 obtain F where hom: "weighted_homogeneous rho sigma (rho+sigma) F"
 and fixed: "biv_poisson(leading_form rho sigma P)F=leading_form rho sigma P"
   using source pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have positive: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 have Fnz: "F\<noteq>0" using fixed Pnz by (auto simp: biv_poisson_def)
 obtain T where T: "T\<in>weyl_algebra" and symbol: "pbw_symbol T=F" and Tdegree: "v_degree rho sigma T=rho+sigma"
   using weightedHomogeneous_symbol_has_operator[OF hom Fnz] by blast
 have Tnz: "T\<noteq>0" using symbol Fnz by auto
 have Tface: "leading_form rho sigma T=F"
   by (simp only: leading_form_def Tdegree symbol native_homogeneous_component_self[OF hom])
 have bracket: "biv_poisson(leading_form rho sigma P)(leading_form rho sigma T)\<noteq>0"
   by (simp only: Tface fixed Pnz not_False_eq_True)
 have result: "v_degree rho sigma (op_comp P T-op_comp T P)=v_degree rho sigma P \<and>
   leading_form rho sigma (op_comp P T-op_comp T P)=leading_form rho sigma P"
   using leading_form_commutator[OF T P sum bracket] by (simp add: Tdegree Tface fixed)
 show ?thesis by (intro exI[of _ T]) (use T Tnz Tdegree hom symbol result in blast)
qed

lemma polynomialRamifiedLift_weightDeg_eq_of_pos:
 fixes P::"complex poly_operator"
 assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)" "0<rho" "rho dvd int l" "0<v_degree rho sigma P"
 shows "ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)=int l*v_degree rho sigma P"
 by (rule polynomial_ramified_lift_weight_degree[OF assms(1,2)])

lemma polynomialRamifiedLift_topFace_eq_cutPoly_of_pos:
 fixes P::"complex poly_operator"
 assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)" "0<rho" "rho dvd int l" "0<v_degree rho sigma P"
 shows "ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)=cut_poly rho sigma P"
 by (rule polynomial_ramified_lift_top_face[OF assms(1,2,3,4)])

lemma preliminary_companion_has_polynomial_cut_witness:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and l: "0<l"
 and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and div: "rho dvd int l"
 shows "\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> T\<noteq>0 \<and>
 ramified_weight_deg l rho sigma (polynomial_ramified_lift l T)=int l*(rho+sigma) \<and>
 ramified_weight_deg l rho sigma (laurent_comp (polynomial_ramified_lift l P)(polynomial_ramified_lift l T)-
   laurent_comp (polynomial_ramified_lift l T)(polynomial_ramified_lift l P))=
   ramified_weight_deg l rho sigma (polynomial_ramified_lift l P) \<and>
 ramified_top_face_polynomial l rho sigma (laurent_comp (polynomial_ramified_lift l P)(polynomial_ramified_lift l T)-
   laurent_comp (polynomial_ramified_lift l T)(polynomial_ramified_lift l P))=
   ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)"
proof -
 obtain T where T: "T\<in>weyl_algebra" and Tnz: "T\<noteq>0"
 and Tdegree: "v_degree rho sigma T=rho+sigma"
 and Hdegree: "v_degree rho sigma (op_comp P T-op_comp T P)=v_degree rho sigma P"
 and Hface: "leading_form rho sigma (op_comp P T-op_comp T P)=leading_form rho sigma P"
   using native_preliminary_actual_operator[OF source pair direction] by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 let ?H="op_comp P T-op_comp T P"
 have H: "?H\<in>weyl_algebra" using P T
   by (auto simp: weyl_algebra_def intro: op_adjoin.comp op_adjoin.diff)
 have comm: "laurent_comp (polynomial_ramified_lift l P)(polynomial_ramified_lift l T)-
   laurent_comp (polynomial_ramified_lift l T)(polynomial_ramified_lift l P)=polynomial_ramified_lift l ?H"
   by (rule polynomial_ramified_lift_commutator[OF l T P, symmetric])
 have weight: "ramified_weight_deg l rho sigma (polynomial_ramified_lift l T)=int l*(rho+sigma)"
   by (simp only: polynomial_ramified_lift_weight_degree[OF l T] Tdegree)
 have degree: "ramified_weight_deg l rho sigma (polynomial_ramified_lift l ?H)=
   ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)"
   by (simp only: polynomial_ramified_lift_weight_degree[OF l H]
       polynomial_ramified_lift_weight_degree[OF l P] Hdegree)
 have cut: "cut_poly rho sigma ?H=cut_poly rho sigma P" by (simp only: cut_poly_def Hface)
 have face: "ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l ?H)=
   ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)"
   by (simp only: polynomial_ramified_lift_top_face[OF l H rho div]
       polynomial_ramified_lift_top_face[OF l P rho div] cut)
 show ?thesis by (intro exI[of _ T]) (use T Tnz weight degree face in \<open>simp only: comm; blast\<close>)
qed

lemma preliminary_companion_has_ramified_cut_witness:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and l: "0<l"
 and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and div: "rho dvd int l"
 shows "\<exists>F. F\<in>ramified_operator_algebra l \<and> F\<noteq>0 \<and>
 ramified_weight_deg l rho sigma F=int l*(rho+sigma) \<and>
 ramified_weight_deg l rho sigma (laurent_comp (polynomial_ramified_lift l P) F-laurent_comp F (polynomial_ramified_lift l P))=
   ramified_weight_deg l rho sigma (polynomial_ramified_lift l P) \<and>
 ramified_top_face_polynomial l rho sigma (laurent_comp (polynomial_ramified_lift l P) F-laurent_comp F (polynomial_ramified_lift l P))=
   ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)"
proof -
 obtain T where T: "T\<in>weyl_algebra" and Tnz: "T\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma (polynomial_ramified_lift l T)=int l*(rho+sigma)"
 and degree: "ramified_weight_deg l rho sigma (laurent_comp (polynomial_ramified_lift l P)(polynomial_ramified_lift l T)-
   laurent_comp (polynomial_ramified_lift l T)(polynomial_ramified_lift l P))=ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)"
 and face: "ramified_top_face_polynomial l rho sigma (laurent_comp (polynomial_ramified_lift l P)(polynomial_ramified_lift l T)-
   laurent_comp (polynomial_ramified_lift l T)(polynomial_ramified_lift l P))=ramified_top_face_polynomial l rho sigma (polynomial_ramified_lift l P)"
   using preliminary_companion_has_polynomial_cut_witness[OF source l pair direction rho div]
     by blast
 have zero: "(0::complex poly_operator)\<in>weyl_algebra" by (simp add: weyl_algebra_def)
 have nonzero: "polynomial_ramified_lift l T\<noteq>0"
 proof
   assume equal_zero: "polynomial_ramified_lift l T=0"
   have equal: "polynomial_ramified_lift l T=polynomial_ramified_lift l (0::complex poly_operator)"
     using equal_zero by simp
   have "T=0" by (rule polynomial_ramified_lift_injective[OF l T zero equal])
   then show False using Tnz by contradiction
 qed
 show ?thesis by (intro exI[of _ "polynomial_ramified_lift l T"])
   (use polynomial_ramified_lift_carrier nonzero weight degree face in blast)
qed

lemma preliminary_companion_maxRoot_cut_grade_negative:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and l: "0<l"
 and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and div: "rho dvd int l" and Pface: "in_direction rho sigma P"
 and cut_degree: "0<degree(cut_poly rho sigma P)"
 and old_end: "((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P))<0"
 shows "((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(cut_poly rho sigma P))<0"
proof -
 let ?LP="polynomial_ramified_lift l P"
 let ?LQ="polynomial_ramified_lift l Q"
 let ?r="(int l div rho)*v_degree rho sigma P"
 let ?k="ramified_cut_exponent l rho sigma"
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P-op_comp P Q=id" using pair by (auto simp: is_counterexample_pair_def)
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have Ppositive: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 obtain F where F: "F\<in>ramified_operator_algebra l" and Fnz: "F\<noteq>0"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp ?LP F-laurent_comp F ?LP)=ramified_weight_deg l rho sigma ?LP"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp ?LP F-laurent_comp F ?LP)=ramified_top_face_polynomial l rho sigma ?LP"
   using preliminary_companion_has_ramified_cut_witness[OF source l pair direction rho div] by blast
 have LP: "?LP\<in>ramified_operator_algebra l" by (rule polynomial_ramified_lift_carrier)
 have LQ: "?LQ\<in>ramified_operator_algebra l" by (rule polynomial_ramified_lift_carrier)
 have comm: "laurent_comp ?LQ ?LP-laurent_comp ?LP ?LQ=id"
   by (rule polynomial_ramified_lift_bracket_one[OF l P Q exact])
 have leading_nonzero: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF Ppositive])
 have support: "biv_support(leading_form rho sigma P)\<noteq>{}"
   using leading_nonzero by (simp only: biv_support_empty_iff not_False_eq_True)
 have exists_point: "\<exists>u. u\<in>biv_support(leading_form rho sigma P)"
   using support by (simp only: ex_in_conv not_False_eq_True)
 obtain u where u: "u\<in>biv_support(leading_form rho sigma P)"
   by (rule exE[OF exists_point]) assumption
 obtain i j where coordinates: "u=(i,j)" by (cases u) simp
 have point: "(i,j)\<in>biv_support(leading_form rho sigma P)"
   using u by (simp only: coordinates)
 have point_data: "(int l*int i,j)\<in>ramified_pbw_support l ?LP \<and>
   ramified_weight l rho sigma (int l*int i,j)=rho*?r"
   by (rule polynomialRamifiedLift_face_point[OF l P div point])
 have member: "(int l*int i,j)\<in>ramified_pbw_support l ?LP" using point_data by blast
 have top: "ramified_weight l rho sigma (int l*int i,j)=rho*?r" using point_data by blast
 have scale: "rho*(int l div rho)=int l" using div by (simp add: dvd_mult_div_cancel mult.commute)
 have positive: "0<rho*?r" by (simp only: mult.assoc[symmetric] scale; use l Ppositive in simp)
 have LPweight: "ramified_weight_deg l rho sigma ?LP=rho*?r"
   by (simp only: polynomial_ramified_lift_weight_degree[OF l P] mult.assoc[symmetric] scale)
 have upper: "ramified_weight l rho sigma (u,n)\<le>rho*?r"
   if "(u,n)\<in>ramified_pbw_support l ?LP" for u n
   using ramified_weight_deg_upper[OF that, where rho=rho and sigma=sigma] by (simp only: LPweight)
 have LPnz: "?LP\<noteq>0" using member l by (auto simp: ramified_pbw_support_def ramified_pbw_coeffs_zero)
 have top_face: "ramified_top_face_polynomial l rho sigma ?LP=cut_poly rho sigma P"
   by (rule polynomial_ramified_lift_top_face[OF l P rho div])
 have cut_face: "ramified_face_polynomial l ?LP ?r ?k=cut_poly rho sigma P"
   by (rule polynomialRamifiedFace_eq_cutPoly[OF l P rho div])
 have Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma ?LP)"
   by (simp only: top_face cut_degree)
 have old_end_lift: "?r-(?k+int l)*int(degree(ramified_face_polynomial l ?LP ?r ?k))<0"
   by (simp only: cut_face old_end)
 obtain c where negative: "?r-(?k+int l)*int(max_root_mult(ramified_face_polynomial l ?LP ?r ?k))<0"
   using ramifiedCutAut_exists_maxRoot_negative_grade_of_source_companion[OF l rho div sum positive LP LQ F comm LPnz Fnz
     member top upper degree face Fweight Pdegree old_end_lift] by blast
 show ?thesis using negative by (simp only: cut_face)
qed

section \<open>Horizontal Corner Full Root\<close>

lemma horizontal_face_cut_coefficient:
 fixes P::"complex poly_operator"
 assumes endpt: "(a,b)\<in>biv_support (leading_form 1 0 P)"
 shows "coeff (cut_poly 1 0 P) j=biv_coeff (leading_form 1 0 P) a j"
proof -
 have homogeneous: "weighted_homogeneous 1 0 (v_degree 1 0 P) (leading_form 1 0 P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have endpoint_weight: "pair_weight 1 0 (a,b)=v_degree 1 0 P"
   using homogeneous endpt unfolding weighted_homogeneous_def by blast
 have weight: "v_degree 1 0 P=int a"
   using endpoint_weight
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult_zero_left add_0_right)
 have row: "coeff (leading_form 1 0 P) j=monom (biv_coeff (leading_form 1 0 P) a j) a"
 proof (rule poly_eqI)
   fix i
   show "coeff (coeff (leading_form 1 0 P) j) i=
     coeff (monom (biv_coeff (leading_form 1 0 P) a j) a) i"
   proof (cases "i=a")
     case True then show ?thesis by (simp add: biv_coeff_def)
   next
     case False
     have zero: "biv_coeff (leading_form 1 0 P) i j=0"
     proof (rule ccontr)
       assume nonzero: "biv_coeff (leading_form 1 0 P) i j\<noteq>0"
       have member: "(i,j)\<in>biv_support (leading_form 1 0 P)"
         using nonzero by (simp add: biv_support_def)
       have member_weight: "pair_weight 1 0 (i,j)=v_degree 1 0 P"
         using homogeneous member unfolding weighted_homogeneous_def by blast
       have equality: "int i=int a"
         using member_weight by (simp only: weight pair_weight_def fst_conv snd_conv
           mult_1_left mult_zero_left add_0_right)
       show False using equality False by (simp only: of_nat_eq_iff)
     qed
     show ?thesis using False zero by (simp add: biv_coeff_def)
   qed
 qed
 show ?thesis by (simp only: cut_poly_coeff row poly_monom; simp)
qed

lemma horizontal_cut_degree_of_min_grade_endpoint:
 fixes P::"complex poly_operator"
 assumes endpt: "(a,b)\<in>biv_support (leading_form 1 0 P)"
 and minimum: "\<And>e. e\<in>biv_support (leading_form 1 0 P) \<Longrightarrow> pair_grade(a,b)\<le>pair_grade e"
 shows "degree (cut_poly 1 0 P)=b"
proof (rule antisym)
 show "degree (cut_poly 1 0 P)\<le>b"
 proof (rule degree_le, intro allI impI)
   fix j assume greater: "b<j"
   show "coeff (cut_poly 1 0 P) j=0"
   proof (rule ccontr)
     assume nonzero: "coeff (cut_poly 1 0 P) j\<noteq>0"
     have member: "(a,j)\<in>biv_support (leading_form 1 0 P)"
       using nonzero by (simp add: horizontal_face_cut_coefficient[OF endpt] biv_support_def)
     show False using minimum[OF member] greater by (simp add: pair_grade_def)
   qed
 qed
 show "b\<le>degree (cut_poly 1 0 P)"
   by (rule le_degree)
      (use endpt in \<open>simp add: horizontal_face_cut_coefficient[OF endpt] biv_support_def\<close>)
qed

lemma horizontal_corner_cutPoly_natDegree:
 fixes P::"complex poly_operator"
 assumes endpt: "(d,2*d)\<in>biv_support (leading_form 1 0 P)"
 and minimum: "\<And>e. e\<in>biv_support (leading_form 1 0 P) \<Longrightarrow> pair_grade(d,2*d)\<le>pair_grade e"
 shows "degree (cut_poly 1 0 P)=2*d"
 by (rule horizontal_cut_degree_of_min_grade_endpoint[OF endpt minimum])

lemma horizontal_normalized_full_root_arithmetic:
 fixes a b d h M::nat
 assumes d: "0<d" and h: "2\<le>h" and a: "a=d*(h-1)" and b: "b=d*h"
 and divisible: "d dvd M" and negative: "a<M" and bound: "M\<le>b"
 shows "M=b"
proof -
 obtain k where M: "M=d*k" using divisible by (elim dvdE)
 have lower: "h-1<k" using negative by (simp only: a M mult_less_cancel1 d)
 have upper: "k\<le>h" using bound by (simp only: b M mult_le_cancel1 d)
 have equal: "k=h" using lower upper h by arith
 show ?thesis by (simp only: M b equal)
qed

lemma horizontal_corner_maxRoot_eq_degree:
 fixes P Q::"complex poly_operator" and a b d n h::nat
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction 1 0"
 and Pdir: "in_direction 1 0 P" and Qdir: "in_direction 1 0 Q"
 and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and a: "a=d*(h-1)" and b: "b=d*h"
 and endpt: "(a,b)\<in>biv_support (leading_form 1 0 P)"
 and minimum: "\<And>e. e\<in>biv_support (leading_form 1 0 P) \<Longrightarrow> pair_grade(a,b)\<le>pair_grade e"
 and weights: "v_degree 1 0 Q*int d=v_degree 1 0 P*int n" and cop: "coprime n d"
 shows "max_root_mult (cut_poly 1 0 P)=b"
proof -
 have positive: "0<(1::nat)" by simp
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair unfolding is_counterexample_pair_def by blast+
 have exact: "op_comp Q P-op_comp P Q=id"
   using pair unfolding is_counterexample_pair_def by blast
 have Ppos: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree 1 0 Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have degree: "degree(cut_poly 1 0 P)=b"
   by (rule horizontal_cut_degree_of_min_grade_endpoint[OF endpt minimum])
 have bp: "0<b" using b d h by simp
 have ab: "a<b" using a b d h by simp
 have hom: "weighted_homogeneous 1 0 (v_degree 1 0 P) (leading_form 1 0 P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have endpoint_weight: "pair_weight 1 0 (a,b)=v_degree 1 0 P"
   using hom endpt unfolding weighted_homogeneous_def by blast
 have weight: "v_degree 1 0 P=int a"
   using endpoint_weight
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult_zero_left add_0_right)
 have sum: "1<v_degree 1 0 P+v_degree 1 0 Q" using Ppos Qpos by arith
 obtain c where selected: "rootMultiplicity c (cut_poly 1 0 P)=max_root_mult(cut_poly 1 0 P)"
 and rootsNat: "nat(v_degree 1 0 Q)*max_root_mult(cut_poly 1 0 P)=
   nat(v_degree 1 0 P)*rootMultiplicity c (cut_poly 1 0 Q)"
   using exactPair_maxRoot_cut_mate_oldFace_endpoints[where l=1 and P=P and Q=Q and rho=1 and sigma=0, simplified]
     positive P Q direction Ppos Qpos Pdir Qdir exact sum by (auto simp: ramified_cut_exponent_def)
 have roots: "v_degree 1 0 Q*int(max_root_mult(cut_poly 1 0 P))=
   v_degree 1 0 P*int(rootMultiplicity c (cut_poly 1 0 Q))"
   using arg_cong[OF rootsNat, of int] Ppos Qpos by simp
 have divisible: "d dvd max_root_mult(cut_poly 1 0 P)"
   using reduced_ratio_root_orders_divide[OF Ppos weights roots cop] by (rule conjunct1)
 have input: "GGVPreliminaryCompanionInput"
   using ggv_preliminary_companion_proved by (simp only: GGVPreliminaryCompanionInput_def)
 have nonmonomial: "1<card(biv_support(leading_form 1 0 P))"
   using Pdir by (simp only: in_direction_def)
 have degreepos: "0<degree(cut_poly 1 0 P)" using degree bp by simp
 have oldnegative: "((int 1 div 1)*v_degree 1 0 P)-
   (ramified_cut_exponent 1 1 0+int 1)*int(degree(cut_poly 1 0 P))<0"
   using ab by (simp add: ramified_cut_exponent_def degree weight)
 have negative: "((int 1 div 1)*v_degree 1 0 P)-
   (ramified_cut_exponent 1 1 0+int 1)*int(max_root_mult(cut_poly 1 0 P))<0"
   by (rule preliminary_companion_maxRoot_cut_grade_negative[where l=1 and P=P and Q=Q and rho=1 and sigma=0,
     OF input positive pair direction _ _ Pdir degreepos oldnegative]) simp_all
 have lower: "a<max_root_mult(cut_poly 1 0 P)"
   using negative by (simp add: ramified_cut_exponent_def weight)
 have bound: "max_root_mult(cut_poly 1 0 P)\<le>b"
   using max_root_mult_degree_bound[of "cut_poly 1 0 P"] by (simp only: degree)
 show ?thesis by (rule horizontal_normalized_full_root_arithmetic[OF _ h a b divisible lower bound])
   (use d in arith)
qed

section \<open>Polynomial Cut Translation\<close>

lemma native_pcompose_power:
 "pcompose (p^k) q=(pcompose p q)^k"
 for p q::"complex poly"
 by (induction k) (simp_all add: pcompose_1 pcompose_mult)

lemma polynomial_monomial_cut_weight_and_translate:
 fixes P R::"complex poly_operator" and sigma::nat and c::complex
 assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra" and Pnz: "P\<noteq>0"
 and positive: "0<v_degree 1 (int sigma) P" and Rpositive: "0<v_degree 1 (int sigma) R"
 and recover:
   "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) c (polynomial_ramified_lift 1 P)"
 shows "v_degree 1 (int sigma) R=v_degree 1 (int sigma) P \<and>
   cut_poly 1 (int sigma) R=pcompose (cut_poly 1 (int sigma) P) [:c,1:]"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have sum: "0<(1::int)+int sigma" by simp
 have zero_carrier: "(0::complex poly_operator)\<in>weyl_algebra" by (simp add: weyl_algebra_def)
 have lift_nz: "polynomial_ramified_lift 1 P\<noteq>0"
   using polynomial_ramified_lift_injective[OF one P zero_carrier] Pnz by auto
 have weight:
   "ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 P)=v_degree 1 (int sigma) P"
   by (simp only: polynomial_ramified_lift_weight_degree[OF one P]; simp)
 have shear: "ramified_weight_deg 1 1 (int sigma) (ramified_cut_aut 1 1 (int sigma) c (polynomial_ramified_lift 1 P))=v_degree 1 (int sigma) P \<and>
   ramified_top_face_polynomial 1 1 (int sigma) (ramified_cut_aut 1 1 (int sigma) c (polynomial_ramified_lift 1 P))=
   pcompose (ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 P)) [:c,1:]"
 proof -
   have scaled_weight:
     "ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 P)=1*v_degree 1 (int sigma) P"
     by (simp only: weight mult_1_left)
   note translated = ramified_cut_aut_top_face_eq_translate_of_weight[
     where l=1 and T="polynomial_ramified_lift 1 P" and rho=1 and sigma="int sigma"
       and c=c and r="v_degree 1 (int sigma) P",
     OF one polynomial_ramified_lift_carrier rho divides sum lift_nz scaled_weight]
   show ?thesis using translated by (simp only: mult_1_left)
 qed
 show ?thesis using shear
   by (simp only: recover[symmetric] polynomial_ramified_lift_weight_degree[OF one R]
     polynomial_ramified_lift_top_face[OF one R rho divides]
     polynomial_ramified_lift_top_face[OF one P rho divides]; simp)
qed

lemma polynomial_monomial_cut_removes_root:
 fixes P Q::"complex poly_operator" and sigma k::nat and lam alpha::complex
 assumes pair: "is_counterexample_pair P Q"
 and cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
 shows "\<exists>R S::complex poly_operator. is_counterexample_pair R S \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P) \<and>
   v_degree 1 (int sigma) R=v_degree 1 (int sigma) P \<and>
   cut_poly 1 (int sigma) R=[:lam:]*[:0,1:]^k"
proof -
 obtain R S where RS: "is_counterexample_pair R S"
 and recover:
   "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P)"
   using polynomial_monomial_cut_recovers_polynomial_counterexample[where sigma=sigma and c=alpha, OF pair]
     by blast
 have P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
   using pair RS by (simp_all add: is_counterexample_pair_def)
 have direction: "is_direction 1 (int sigma)" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 (int sigma) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Rpositive: "0<v_degree 1 (int sigma) R"
   by (rule counterexample_vDeg_pos_all_directions[OF RS direction])
 have Pnz: "P\<noteq>0" using positive by auto
 have translate: "v_degree 1 (int sigma) R=v_degree 1 (int sigma) P \<and>
   cut_poly 1 (int sigma) R=pcompose (cut_poly 1 (int sigma) P) [:alpha,1:]"
   by (rule polynomial_monomial_cut_weight_and_translate[OF P R Pnz positive Rpositive recover])
 have affine: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have newcut: "cut_poly 1 (int sigma) R=[:lam:]*[:0,1:]^k"
   using conjunct2[OF translate]
   by (simp add: cut pcompose_smult native_pcompose_power affine)
 show ?thesis by (intro exI[of _ R] exI[of _ S]) (use RS recover translate newcut in blast)
qed

section \<open>Ramified Grade Exact Pair\<close>

lemma LaurentUpper_derivative_pow:
  fixes j::nat
  assumes upper: "laurent_upper f B"
  shows "laurent_upper ((ramified_derivative l ^^ j) f) (B-int l*int j)"
proof (induction j)
  case 0
  show ?case using upper by simp
next
  case (Suc j)
  have step:
    "laurent_upper (ramified_derivative l ((ramified_derivative l ^^ j) f)) (B-int l*int j-int l)"
    by (rule laurent_upper_derivative[OF Suc.IH])
  show ?case using step by (simp add: funpow.simps(2) algebra_simps)
qed

lemma LaurentUpper_neg_local:
  "laurent_upper f B \<Longrightarrow> laurent_upper (-f) B"
  by (auto simp: laurent_upper_def Poly_Mapping.in_keys_iff)

lemma LaurentUpper_sub_local:
  assumes "laurent_upper f B" "laurent_upper g B"
  shows "laurent_upper (f-g) B"
  by (simp only: diff_conv_add_uminus)
     (rule laurent_upper_add[OF assms(1) LaurentUpper_neg_local[OF assms(2)]])

lemma ramified_negative_grade_lowers_upper:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and negative: "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow> fst p-int l*int(snd p)<0"
    and upper: "laurent_upper f B"
  shows "laurent_upper (T f) (B-1)"
proof -
  have coefficient:
    "\<And>j. laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j) (int l*int j-1)"
  proof (unfold laurent_upper_def, intro ballI)
    fix j i assume i: "i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)"
    have member: "(i,j)\<in>ramified_pbw_support l T"
      using i
        by (simp add: ramified_pbw_support_mem_iff[OF l T] ramified_pbw_coeff_def
            Poly_Mapping.in_keys_iff)
    have "i-int l*int j<0" using negative[OF member] by simp
    then show "i\<le>int l*int j-1" by arith
  qed
  have summands: "\<And>j. laurent_upper
    (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j * (ramified_derivative l ^^ j) f) (B-1)"
  proof -
    fix j
    have derivative: "laurent_upper ((ramified_derivative l ^^ j) f) (B-int l*int j)"
      by (rule LaurentUpper_derivative_pow[where j=j and l=l, OF upper])
    have product: "laurent_upper
      (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j * (ramified_derivative l ^^ j) f)
      ((int l*int j-1)+(B-int l*int j))"
      by (rule laurent_upper_mul[OF coefficient[of j] derivative])
    show "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j *
      (ramified_derivative l ^^ j) f) (B-1)"
      using product by (simp add: algebra_simps)
  qed
  have sum: "laurent_upper (ramified_normal_eval l (ramified_pbw_coeffs l T) f) (B-1)"
    by (simp only: ramified_normal_eval_apply) (rule laurent_upper_finset_sum, simp, rule summands)
  show ?thesis using sum by (simp only: ramified_pbw_coeffs_eval[OF l T])
qed

lemma LaurentUpper_one_not_negative:
  "\<not>laurent_upper (1::ramified_laurent) (-1)"
proof
  assume upper: "laurent_upper (1::ramified_laurent) (-1)"
  have member: "0\<in>Poly_Mapping.keys (1::ramified_laurent)" by simp
  have "(0::int)\<le>-1" using upper member by (simp only: laurent_upper_def; blast)
  then show False by arith
qed

lemma ramified_exact_pair_has_nonnegative_grade_point:
  assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and exact: "laurent_comp Q P-laurent_comp P Q=id"
  shows "(\<exists>p\<in>ramified_pbw_support l P. 0\<le>fst p-int l*int(snd p)) \<or>
    (\<exists>p\<in>ramified_pbw_support l Q. 0\<le>fst p-int l*int(snd p))"
proof (rule ccontr)
  assume none: "\<not>((\<exists>p\<in>ramified_pbw_support l P. 0\<le>fst p-int l*int(snd p)) \<or>
    (\<exists>p\<in>ramified_pbw_support l Q. 0\<le>fst p-int l*int(snd p)))"
  have Pnegative: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> fst p-int l*int(snd p)<0"
    and Qnegative: "\<And>p. p\<in>ramified_pbw_support l Q \<Longrightarrow> fst p-int l*int(snd p)<0"
    using none by auto
  have Pone: "laurent_upper (P 1) (-1)"
    using ramified_negative_grade_lowers_upper[OF l P Pnegative laurent_upper_one] by simp
  have Qone: "laurent_upper (Q 1) (-1)"
    using ramified_negative_grade_lowers_upper[OF l Q Qnegative laurent_upper_one] by simp
  have QPone: "laurent_upper (Q (P 1)) (-2)"
    using ramified_negative_grade_lowers_upper[OF l Q Qnegative Pone] by simp
  have PQone: "laurent_upper (P (Q 1)) (-2)"
    using ramified_negative_grade_lowers_upper[OF l P Pnegative Qone] by simp
  have equation: "Q (P (1::ramified_laurent))-P (Q 1)=1"
    using arg_cong[OF exact, of "\<lambda>T. T (1::ramified_laurent)"] by (simp add: laurent_comp_def)
  have upper: "laurent_upper (1::ramified_laurent) (-2)"
    using LaurentUpper_sub_local[OF QPone PQone] by (simp only: equation)
  have "laurent_upper (1::ramified_laurent) (-1)" by (rule laurent_upper_mono[OF _ upper]) simp
  then show False using LaurentUpper_one_not_negative by blast
qed

lemma ramified_nonnegative_grade_below_old_order:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and weight: "ramified_weight l rho sigma B\<le>ramified_weight l rho sigma E"
    and Enegative: "fst E-int l*int(snd E)<0"
    and Bnonnegative: "0\<le>fst B-int l*int(snd B)"
  shows "snd B<snd E"
proof (rule ccontr)
  assume bad: "\<not>snd B<snd E"
  have order: "0\<le>int(snd B)-int(snd E)" using bad by simp
  have gap: "0<(fst B-int l*int(snd B))-(fst E-int l*int(snd E))"
    using Enegative Bnonnegative by arith
  have first: "0<rho*((fst B-int l*int(snd B))-(fst E-int l*int(snd E)))"
    by (rule mult_pos_pos[OF rho gap])
  have index: "0\<le>int l*(rho+sigma)" using l positive by simp
  have second: "0\<le>(int l*(rho+sigma))*(int(snd B)-int(snd E))"
    by (rule mult_nonneg_nonneg[OF index order])
  have identity: "ramified_weight l rho sigma B-ramified_weight l rho sigma E=
    rho*((fst B-int l*int(snd B))-(fst E-int l*int(snd E)))+
    (int l*(rho+sigma))*(int(snd B)-int(snd E))"
    by (simp add: ramified_weight_def algebra_simps)
  show False using first second weight identity by linarith
qed

lemma ramifiedSupport_first_slope_before_grade_direction:
  fixes S :: "(int\<times>nat) set" and tFirst :: rat
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and Eweight: "ramified_weight l rho sigma E=V"
    and Egrade: "fst E-int l*int(snd E)<0" and Bgrade: "0\<le>fst B-int l*int(snd B)"
    and top: "\<And>p. p\<in>S \<Longrightarrow> ramified_weight l rho sigma p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(ramified_weight l rho sigma p)-tFirst*of_nat(snd p)\<le>
      of_int V-tFirst*of_nat(snd E)"
    and member: "B\<in>S"
  shows "tFirst<of_nat l*of_int(rho+sigma)"
proof -
  let ?later = "of_nat l*of_int(rho+sigma)::rat"
  have later: "0<?later" using l positive by simp
  have identity: "\<And>p. of_int(ramified_weight l rho sigma p)-?later*of_nat(snd p)=
    of_int rho*(of_int(fst p)-of_nat l*of_nat(snd p))"
    by (simp add: ramified_weight_def algebra_simps)
  have Eneg: "(of_int(fst E)-of_nat l*of_nat(snd E)::rat)<0"
  proof -
    have "(of_int(fst E-int l*int(snd E))::rat)<0" using Egrade by (simp only: of_int_less_0_iff)
    then show ?thesis by (simp only: of_int_diff of_int_mult of_int_of_nat_eq)
  qed
  have Bnonneg: "(0::rat)\<le>of_int(fst B)-of_nat l*of_nat(snd B)"
  proof -
    have "(0::rat)\<le>of_int(fst B-int l*int(snd B))" using Bgrade by (simp only: of_int_0_le_iff)
    then show ?thesis by (simp only: of_int_diff of_int_mult of_int_of_nat_eq)
  qed
  have rhoQ: "(0::rat)<of_int rho" using rho by simp
  have Eproduct: "of_int rho*(of_int(fst E)-of_nat l*of_nat(snd E))<(0::rat)"
    by (rule mult_pos_neg[OF rhoQ Eneg])
  have Bproduct: "(0::rat)\<le>of_int rho*(of_int(fst B)-of_nat l*of_nat(snd B))"
    by (rule mult_nonneg_nonneg) (use rhoQ Bnonneg in auto)
  have exceeds:
    "of_int V-?later*of_nat(snd E)<of_int(ramified_weight l rho sigma B)-?later*of_nat(snd B)"
    using Eproduct Bproduct by (simp only: Eweight[symmetric] identity; linarith)
  show ?thesis
    by (rule finiteSupport_first_slope_lt_of_later_exceedance[OF later top first member exceeds])
qed

lemma ramifiedSupport_exists_early_adjacent_slope:
  fixes S :: "(int\<times>nat) set"
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma" and finite: "finite S"
    and Eweight: "ramified_weight l rho sigma E=V"
    and Egrade: "fst E-int l*int(snd E)<0" and Bgrade: "0\<le>fst B-int l*int(snd B)"
    and member: "B\<in>S"
    and top: "\<And>p. p\<in>S \<Longrightarrow> ramified_weight l rho sigma p\<le>V"
    and start: "\<And>p. p\<in>S \<Longrightarrow> ramified_weight l rho sigma p=V \<Longrightarrow> snd E\<le>snd p"
  shows "\<exists>t::rat. 0<t \<and> t<of_nat l*of_int(rho+sigma) \<and>
    (\<forall>p\<in>S. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int V-t*of_nat(snd E)) \<and>
    (\<exists>C\<in>S. snd C<snd E \<and> of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int V-t*of_nat(snd E))"
proof -
  have bound: "ramified_weight l rho sigma B\<le>ramified_weight l rho sigma E"
    using top[OF member] by (simp only: Eweight)
  have order: "snd B<snd E"
    by (rule ramified_nonnegative_grade_below_old_order[OF l rho positive bound Egrade Bgrade])
  obtain t :: rat where t: "0<t" and first: "\<forall>p\<in>S. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>
      of_int V-t*of_nat(snd E)"
    and tied:
      "\<exists>C\<in>S. snd C<snd E \<and> of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int V-t*of_nat(snd E)"
    using finiteSupport_exists_adjacent_rational_slope[where S=S and w="ramified_weight l rho sigma"
      and V=V and M="snd E", OF finite top start] member order by blast
  have first_bound: "of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>
      of_int V-t*of_nat(snd E)" if p: "p\<in>S" for p
    by (rule bspec[OF first p])
  have before: "t<of_nat l*of_int(rho+sigma)"
    by (rule ramifiedSupport_first_slope_before_grade_direction[where S=S and E=E and B=B and V=V and tFirst=t,
      OF l rho positive Eweight Egrade Bgrade top first_bound member])
  show ?thesis using t before first tied by blast
qed

lemma ramified_exact_pair_exists_early_adjacent_slope:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and exact: "laurent_comp Q P-laurent_comp P Q=id"
    and EPweight: "ramified_weight l rho sigma EP=VP"
    and EQweight: "ramified_weight l rho sigma EQ=VQ"
    and EPgrade: "fst EP-int l*int(snd EP)<0" and EQgrade: "fst EQ-int l*int(snd EQ)<0"
    and Ptop: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma p\<le>VP"
    and Qtop: "\<And>p. p\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma p\<le>VQ"
    and Pstart: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma p=VP \<Longrightarrow> snd EP\<le>snd p"
    and Qstart: "\<And>p. p\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma p=VQ \<Longrightarrow> snd EQ\<le>snd p"
  shows "(\<exists>t::rat. 0<t \<and> t<of_nat l*of_int(rho+sigma) \<and>
    (\<forall>p\<in>ramified_pbw_support l P. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd EP)) \<and>
    (\<exists>C\<in>ramified_pbw_support l P. snd C<snd EP \<and> of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int VP-t*of_nat(snd EP))) \<or>
    (\<exists>t::rat. 0<t \<and> t<of_nat l*of_int(rho+sigma) \<and>
    (\<forall>p\<in>ramified_pbw_support l Q. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int VQ-t*of_nat(snd EQ)) \<and>
    (\<exists>C\<in>ramified_pbw_support l Q. snd C<snd EQ \<and> of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int VQ-t*of_nat(snd EQ)))"
proof -
  have alternatives: "(\<exists>B\<in>ramified_pbw_support l P. 0\<le>fst B-int l*int(snd B)) \<or>
    (\<exists>B\<in>ramified_pbw_support l Q. 0\<le>fst B-int l*int(snd B))"
    by (rule ramified_exact_pair_has_nonnegative_grade_point[OF l P Q exact])
  show ?thesis
  proof (cases rule: disjE[OF alternatives])
    case 1
    then obtain B where B: "B\<in>ramified_pbw_support l P" and grade: "0\<le>fst B-int l*int(snd B)"
      by blast
    show ?thesis by (rule disjI1, rule ramifiedSupport_exists_early_adjacent_slope[
      OF l rho positive ramified_pbw_support_finite EPweight EPgrade grade B Ptop Pstart])
  next
    case 2
    then obtain B where B: "B\<in>ramified_pbw_support l Q" and grade: "0\<le>fst B-int l*int(snd B)"
      by blast
    show ?thesis by (rule disjI2, rule ramifiedSupport_exists_early_adjacent_slope[
      OF l rho positive ramified_pbw_support_finite EQweight EQgrade grade B Qtop Qstart])
  qed
qed

section \<open>Ramified Origin Stripping\<close>

definition ramified_without_origin :: "nat\<Rightarrow>laurent_operator\<Rightarrow>laurent_operator" where
 "ramified_without_origin l T=T-normal_smult (ramified_pbw_coeff l T 0 0) id"

lemma ramified_without_origin_carrier:
 assumes "T\<in>ramified_operator_algebra l"
 shows "ramified_without_origin l T\<in>ramified_operator_algebra l"
 unfolding ramified_without_origin_def
 by (rule ramified_algebra_diff[OF assms ramified_algebra_smult])
   (simp add: ramified_operator_algebra_def)

lemma ramifiedWithoutOrigin_coeff:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_coeff l (ramified_without_origin l T) (fst p) (snd p)=
   ramified_pbw_coeff l T (fst p) (snd p)-ramified_pbw_coeff l T 0 0*ramified_pbw_coeff l id (fst p) (snd p)"
proof -
 have one: "id\<in>ramified_operator_algebra l" by (simp add: ramified_operator_algebra_def)
 show ?thesis unfolding ramified_without_origin_def ramified_pbw_coeff_def
   by (simp add: ramified_pbw_coeffs_diff[OF l T ramified_algebra_smult[OF one]]
     ramified_pbw_coeffs_smult[OF l one] Poly_Mapping.lookup_minus ramified_pbw_smult_lookup laurent_smult_lookup)
qed

lemma ramifiedWithoutOrigin_coeff_origin:
 assumes "0<l" "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_coeff l (ramified_without_origin l T) 0 0=0"
 using ramifiedWithoutOrigin_coeff[where p="(0,0)", OF assms]
 by (simp add: ramified_pbw_coeff_def ramified_pbw_coeffs_one_coeff_at_origin[OF assms(1)])

lemma ramifiedWithoutOrigin_coeff_ne_origin:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and other: "p\<noteq>(0,0)"
 shows "ramified_pbw_coeff l (ramified_without_origin l T) (fst p) (snd p)=ramified_pbw_coeff l T (fst p) (snd p)"
proof -
 have zero: "ramified_pbw_coeff l id (fst p) (snd p)=0"
 proof (rule ccontr)
   assume nonzero: "ramified_pbw_coeff l id (fst p) (snd p)\<noteq>0"
   have member: "fst p\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l id)(snd p))"
     using nonzero by (simp add: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)
   have "snd p=0 \<and> fst p=0" by (rule ramified_pbw_coeffs_one_coeff_support[OF l member])
   then show False using other by (simp add: prod_eq_iff)
 qed
 show ?thesis by (simp only: ramifiedWithoutOrigin_coeff[OF l T] zero mult_zero_right diff_zero)
qed

lemma ramifiedWithoutOrigin_exact_pair:
 assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 shows "laurent_comp(ramified_without_origin l Q)(ramified_without_origin l P)-
   laurent_comp(ramified_without_origin l P)(ramified_without_origin l Q)=id"
proof -
 have Pl: "laurent_linear P" and Ql: "laurent_linear Q"
   using ramified_operator_algebra_linear[OF P] ramified_operator_algebra_linear[OF Q] by blast+
 have negation: "laurent_smult (-1) g=-g" for g
   by (rule Poly_Mapping.poly_mapping_eqI) simp
 have linear: "T(f-g)=T f-T g" if "laurent_linear T" for T f g
 proof -
   have add: "T(f+laurent_smult (-1) g)=T f+T(laurent_smult (-1) g)"
   and scale: "T(laurent_smult (-1)g)=laurent_smult (-1)(T g)"
     using that unfolding laurent_linear_def by blast+
   show ?thesis using add scale by (simp only: negation diff_conv_add_uminus)
 qed
 have scale: "T(laurent_smult c f)=laurent_smult c(T f)" if "laurent_linear T" for T c f
   using that unfolding laurent_linear_def by blast
 have shift: "laurent_comp(Q-normal_smult b id)(P-normal_smult a id)-
   laurent_comp(P-normal_smult a id)(Q-normal_smult b id)=laurent_comp Q P-laurent_comp P Q" for a b
 proof (rule ext)
   fix f
   show "(laurent_comp(Q-normal_smult b id)(P-normal_smult a id)-
     laurent_comp(P-normal_smult a id)(Q-normal_smult b id)) f=
     (laurent_comp Q P-laurent_comp P Q) f"
   proof (rule Poly_Mapping.poly_mapping_eqI)
     fix k
     show "Poly_Mapping.lookup ((laurent_comp(Q-normal_smult b id)(P-normal_smult a id)-
       laurent_comp(P-normal_smult a id)(Q-normal_smult b id)) f) k=
       Poly_Mapping.lookup ((laurent_comp Q P-laurent_comp P Q) f) k"
       unfolding laurent_comp_def normal_smult_def
       by (simp only: minus_apply id_apply linear[OF Pl] linear[OF Ql]
         scale[OF Pl] scale[OF Ql] laurent_smult_diff Poly_Mapping.lookup_minus
         laurent_smult_lookup; Groebner_Basis.algebra)
   qed
 qed
 show ?thesis by (simp only: ramified_without_origin_def shift exact)
qed

lemma ramifiedWithoutOrigin_negative:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 and only: "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow> 0\<le>fst p-int l*int(snd p) \<Longrightarrow> p=(0,0)"
 shows "\<And>p. p\<in>ramified_pbw_support l (ramified_without_origin l T) \<Longrightarrow> fst p-int l*int(snd p)<0"
proof -
 fix p assume member: "p\<in>ramified_pbw_support l (ramified_without_origin l T)"
 have carrier: "ramified_without_origin l T\<in>ramified_operator_algebra l"
   by (rule ramified_without_origin_carrier[OF T])
 have paired: "(fst p,snd p)\<in>ramified_pbw_support l (ramified_without_origin l T)"
   using member by (simp only: prod.collapse)
 have nonzero: "ramified_pbw_coeff l (ramified_without_origin l T) (fst p) (snd p)\<noteq>0"
   by (rule iffD1[OF ramified_pbw_support_mem_iff[OF l carrier] paired])
 have other: "p\<noteq>(0,0)" using nonzero ramifiedWithoutOrigin_coeff_origin[OF l T] by auto
 have original_coefficient: "ramified_pbw_coeff l T (fst p) (snd p)\<noteq>0"
   using nonzero by (simp only: ramifiedWithoutOrigin_coeff_ne_origin[OF l T other]; blast)
 have original_pair: "(fst p,snd p)\<in>ramified_pbw_support l T"
   by (rule iffD2[OF ramified_pbw_support_mem_iff[OF l T] original_coefficient])
 have original: "p\<in>ramified_pbw_support l T"
   using original_pair by (simp only: prod.collapse)
 have not_nonnegative: "\<not>0\<le>fst p-int l*int(snd p)"
 proof
   assume nonnegative: "0\<le>fst p-int l*int(snd p)"
   have equal: "p=(0,0)" by (rule only[OF original nonnegative])
   show False using equal other by contradiction
 qed
 show "fst p-int l*int(snd p)<0" using not_nonnegative by arith
qed

lemma ramified_exact_pair_has_nonorigin_nonnegative_grade_point:
 assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 shows "(\<exists>p\<in>ramified_pbw_support l P. p\<noteq>(0,0) \<and> 0\<le>fst p-int l*int(snd p)) \<or>
   (\<exists>q\<in>ramified_pbw_support l Q. q\<noteq>(0,0) \<and> 0\<le>fst q-int l*int(snd q))"
proof (rule ccontr)
 assume none: "\<not>?thesis"
 have Ponly: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> 0\<le>fst p-int l*int(snd p) \<Longrightarrow> p=(0,0)"
 and Qonly: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow> 0\<le>fst q-int l*int(snd q) \<Longrightarrow> q=(0,0)"
   using none by blast+
 have strippedP: "ramified_without_origin l P\<in>ramified_operator_algebra l"
   by (rule ramified_without_origin_carrier[OF P])
 have strippedQ: "ramified_without_origin l Q\<in>ramified_operator_algebra l"
   by (rule ramified_without_origin_carrier[OF Q])
 have stripped_exact: "laurent_comp(ramified_without_origin l Q)(ramified_without_origin l P)-
   laurent_comp(ramified_without_origin l P)(ramified_without_origin l Q)=id"
   by (rule ramifiedWithoutOrigin_exact_pair[OF l P Q exact])
 show False
   using ramified_exact_pair_has_nonnegative_grade_point[OF l strippedP strippedQ stripped_exact]
   ramifiedWithoutOrigin_negative[OF l P Ponly] ramifiedWithoutOrigin_negative[OF l Q Qonly]
     by fastforce
qed

end
