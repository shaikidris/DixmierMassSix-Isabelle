theory Ramified_Slope_Alignment
  imports Polynomial_Cut_Companion "HOL.Rat" Ramified_First_Face_Poisson
begin

text \<open>Ramified rational tilt directions, common integral faces, exact weight lowers,
canonical face minima, unequal face exclusions, and common adjacent directions.\<close>

section \<open>Ramified Rational Tilt Direction\<close>

definition rationalTiltRho :: "nat \<Rightarrow> int \<Rightarrow> rat \<Rightarrow> int" where
  "rationalTiltRho l rho t=rho*int l*snd(quotient_of t)"
definition rationalTiltSigma :: "nat \<Rightarrow> int \<Rightarrow> rat \<Rightarrow> int" where
  "rationalTiltSigma l sigma t=sigma*int l*snd(quotient_of t)-fst(quotient_of t)"

lemma rationalTilt_weight_scale:
  "(of_int(ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) p)::rat)=
    of_nat l*of_int(snd(quotient_of t))*(of_int(ramified_weight l rho sigma p)-t*of_nat(snd p))"
proof -
  obtain a b where quotient: "quotient_of t=(a,b)" by (cases "quotient_of t") auto
  have denominator: "0<b" by (rule quotient_of_denom_pos[OF quotient])
  have fraction: "t=of_int a/of_int b" by (rule quotient_of_div[OF quotient])
  have numerator: "(t*of_int b::rat)=of_int a" using denominator by (simp add: fraction)
  show ?thesis
    by (simp only: rationalTiltRho_def rationalTiltSigma_def quotient fst_conv snd_conv
      ramified_weight_def of_int_mult of_int_diff of_int_of_nat_eq;
      simp add: algebra_simps; use numerator in blast)
qed

lemma rationalTilt_rho_pos:
  assumes l: "0<l" and rho: "0<rho"
  shows "0<rationalTiltRho l rho t"
proof -
  have denominator: "0<snd(quotient_of t)" by (rule quotient_of_denom_pos')
  show ?thesis
    by (simp only: rationalTiltRho_def) (intro mult_pos_pos rho denominator, use l in simp)
qed

lemma rationalTilt_sum_pos:
  assumes early: "t<(of_nat l*of_int(rho+sigma)::rat)"
  shows "0<rationalTiltRho l rho t+rationalTiltSigma l sigma t"
proof -
  obtain a b where quotient: "quotient_of t=(a,b)" by (cases "quotient_of t") auto
  have denominator: "0<b" by (rule quotient_of_denom_pos[OF quotient])
  have fraction: "t=of_int a/of_int b" by (rule quotient_of_div[OF quotient])
  have numerator: "(of_int b::rat)*t=of_int a" using denominator by (simp add: fraction)
  have multiplied: "(of_int b::rat)*t<of_int b*(of_nat l*of_int(rho+sigma))"
    by (rule mult_strict_left_mono[OF early]) (use denominator in simp)
  have rational: "(of_int a::rat)<of_int(b*int l*(rho+sigma))"
    using multiplied by (simp add: numerator)
  have integral: "a<b*int l*(rho+sigma)" using rational by (simp only: of_int_less_iff)
  show ?thesis using integral
    by (simp add: rationalTiltRho_def rationalTiltSigma_def quotient algebra_simps)
qed

lemma rationalTilt_support_bound:
  assumes l: "0<l"
    and bound: "\<And>p. p\<in>S \<Longrightarrow> (of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)\<le>
      of_int(ramified_weight l rho sigma E)-t*of_nat(snd E)"
  shows "\<forall>p\<in>S. ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) p\<le>
    ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) E"
proof (intro ballI)
  fix p assume member: "p\<in>S"
  have denominator: "0<snd(quotient_of t)" by (rule quotient_of_denom_pos')
  have scale: "(0::rat)\<le>of_nat l*of_int(snd(quotient_of t))" using l denominator by simp
  have multiplied: "of_nat l*of_int(snd(quotient_of t))*(of_int(ramified_weight l rho sigma p)-t*of_nat(snd p))\<le>
    of_nat l*of_int(snd(quotient_of t))*(of_int(ramified_weight l rho sigma E)-t*of_nat(snd E))"
    by (rule mult_left_mono[OF bound[OF member] scale])
  have rational: "(of_int(ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) p)::rat)\<le>
    of_int(ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) E)"
    using multiplied by (simp only: rationalTilt_weight_scale)
  show "ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) p\<le>
    ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) E" using rational by simp
qed

lemma rationalTilt_before_first_slope_singleton:
  fixes S :: "(int\<times>nat) set" and t tFirst :: rat
  assumes l: "0<l" and rho: "0<rho" and positive: "0<t" and before: "t<tFirst"
    and Fweight: "ramified_weight l rho sigma F=V"
    and top: "\<And>p. p\<in>S \<Longrightarrow> ramified_weight l rho sigma p\<le>V"
    and first: "\<And>p. p\<in>S \<Longrightarrow> of_int(ramified_weight l rho sigma p)-tFirst*of_nat(snd p)\<le>
      of_int V-tFirst*of_nat(snd F)"
    and member: "p\<in>S"
    and new_weight: "ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) p=
      ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) F"
  shows "p=F"
proof -
  have denominator: "0<snd(quotient_of t)" by (rule quotient_of_denom_pos')
  have scale: "(of_nat l*of_int(snd(quotient_of t))::rat)\<noteq>0" using l denominator by simp
  have multiplied: "(of_nat l*of_int(snd(quotient_of t))::rat)*(of_int(ramified_weight l rho sigma p)-t*of_nat(snd p))=
    (of_nat l*of_int(snd(quotient_of t)))*(of_int(ramified_weight l rho sigma F)-t*of_nat(snd F))"
    using arg_cong[OF new_weight, of "\<lambda>n::int. of_int n::rat"]
      by (simp only: rationalTilt_weight_scale)
  have tie: "(of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)=of_int V-t*of_nat(snd F)"
    using multiplied scale by (simp add: Fweight)
  show ?thesis
    by (rule ramifiedSupport_before_first_slope_singleton[OF rho Fweight positive before top first member tie])
qed

section \<open>Ramified Common Integral Face\<close>

lemma rationalTilt_tied_weight:
  assumes l: "0<l"
    and tie: "(of_int(ramified_weight l rho sigma B)::rat)-t*of_nat(snd B)=
      of_int(ramified_weight l rho sigma E)-t*of_nat(snd E)"
  shows "ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) B=
    ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) E"
proof -
  have multiplied: "(of_nat l*of_int(snd(quotient_of t))::rat)*(of_int(ramified_weight l rho sigma B)-t*of_nat(snd B))=
    (of_nat l*of_int(snd(quotient_of t)))*(of_int(ramified_weight l rho sigma E)-t*of_nat(snd E))"
    by (rule arg_cong[OF tie])
  have rational: "(of_int(ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) B)::rat)=
    of_int(ramified_weight l (rationalTiltRho l rho t) (rationalTiltSigma l sigma t) E)"
    using multiplied by (simp only: rationalTilt_weight_scale)
  show ?thesis using rational by simp
qed

lemma ramified_common_rational_tilt_integral_face:
  assumes l: "0<l" and rho: "0<rho"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and early: "t<(of_nat l*of_int(rho+sigma)::rat)"
    and E: "E\<in>ramified_pbw_support l P" and F: "F\<in>ramified_pbw_support l Q"
    and BP: "BP\<in>ramified_pbw_support l P" and BQ: "BQ\<in>ramified_pbw_support l Q"
    and Eweight: "ramified_weight l rho sigma E=VP" and Fweight: "ramified_weight l rho sigma F=VQ"
    and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
      (of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd E)"
    and Qfirst: "\<And>p. p\<in>ramified_pbw_support l Q \<Longrightarrow>
      (of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)\<le>of_int VQ-t*of_nat(snd F)"
    and BPtie:
      "(of_int(ramified_weight l rho sigma BP)::rat)-t*of_nat(snd BP)=of_int VP-t*of_nat(snd E)"
    and BQtie:
      "(of_int(ramified_weight l rho sigma BQ)::rat)-t*of_nat(snd BQ)=of_int VQ-t*of_nat(snd F)"
  shows "\<exists>rho' sigma'::int. rho'=rationalTiltRho l rho t \<and> sigma'=rationalTiltSigma l sigma t \<and>
    0<rho' \<and> 0<rho'+sigma' \<and>
    (\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho' sigma' p\<le>ramified_weight l rho' sigma' E) \<and>
    (\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l rho' sigma' q\<le>ramified_weight l rho' sigma' F) \<and>
    ramified_weight l rho' sigma' E=ramified_weight_deg l rho' sigma' P \<and>
    ramified_weight l rho' sigma' F=ramified_weight_deg l rho' sigma' Q \<and>
    ramified_weight l rho' sigma' BP=ramified_weight_deg l rho' sigma' P \<and>
    ramified_weight l rho' sigma' BQ=ramified_weight_deg l rho' sigma' Q"
proof -
  let ?r = "rationalTiltRho l rho t"
  let ?s = "rationalTiltSigma l sigma t"
  have r: "0<?r" by (rule rationalTilt_rho_pos[OF l rho])
  have sum: "0<?r+?s" by (rule rationalTilt_sum_pos[OF early])
  have Pbound: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l ?r ?s p\<le>ramified_weight l ?r ?s E"
    by (rule rationalTilt_support_bound[OF l]) (use Pfirst in \<open>simp only: Eweight\<close>)
  have Qbound: "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l ?r ?s q\<le>ramified_weight l ?r ?s F"
    by (rule rationalTilt_support_bound[OF l]) (use Qfirst in \<open>simp only: Fweight\<close>)
  have Etop: "ramified_weight l ?r ?s E=ramified_weight_deg l ?r ?s P"
    by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use E Pbound in auto)
  have Ftop: "ramified_weight l ?r ?s F=ramified_weight_deg l ?r ?s Q"
    by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use F Qbound in auto)
  have BPE: "ramified_weight l ?r ?s BP=ramified_weight l ?r ?s E"
    by (rule rationalTilt_tied_weight[OF l]) (use BPtie in \<open>simp only: Eweight\<close>)
  have BQF: "ramified_weight l ?r ?s BQ=ramified_weight l ?r ?s F"
    by (rule rationalTilt_tied_weight[OF l]) (use BQtie in \<open>simp only: Fweight\<close>)
  have BPtop: "ramified_weight l ?r ?s BP=ramified_weight_deg l ?r ?s P"
    by (rule trans[OF BPE Etop])
  have BQtop: "ramified_weight l ?r ?s BQ=ramified_weight_deg l ?r ?s Q"
    by (rule trans[OF BQF Ftop])
  show ?thesis
    by (rule exI[where x="?r"], rule exI[where x="?s"], intro conjI)
       (rule refl r sum Pbound Qbound Etop Ftop BPtop BQtop)+
qed

lemma ramified_common_integral_face_primitive:
  assumes l: "0<l" and R: "0<R" and sum: "0<R+S"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and E: "E\<in>ramified_pbw_support l P" and F: "F\<in>ramified_pbw_support l Q"
    and Pupper: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l R S p\<le>ramified_weight l R S E"
    and Qupper: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l R S q\<le>ramified_weight l R S F"
    and Ptie: "ramified_weight l R S BP=ramified_weight l R S E"
    and Qtie: "ramified_weight l R S BQ=ramified_weight l R S F"
  shows "\<exists>r s g::int. 0<g \<and> R=g*r \<and> S=g*s \<and> is_direction r s \<and> 0<r \<and>
    ramified_weight l r s E=ramified_weight_deg l r s P \<and>
    ramified_weight l r s F=ramified_weight_deg l r s Q \<and>
    ramified_weight l r s BP=ramified_weight_deg l r s P \<and>
    ramified_weight l r s BQ=ramified_weight_deg l r s Q"
proof -
  let ?g = "gcd R S"
  let ?r = "R div ?g"
  let ?s = "S div ?g"
  have g: "0<?g" using R by simp
  have Re: "R=?g*?r" by (simp add: dvd_mult_div_cancel gcd_dvd1)
  have Se: "S=?g*?s" by (simp add: dvd_mult_div_cancel gcd_dvd2)
  have product_positive: "0<?g*?r" using R Re by arith
  have r: "0<?r" using product_positive g by (simp only: zero_less_mult_iff; arith)
  have summed: "?g*(?r+?s)=R+S" by (simp only: distrib_left Re[symmetric] Se[symmetric])
  have product_sum_positive: "0<?g*(?r+?s)" using sum summed by arith
  have positive: "0<?r+?s" using product_sum_positive g
    by (simp only: zero_less_mult_iff; arith)
  have coprime: "coprime ?r ?s" by (rule div_gcd_coprime) (use R in auto)
  have gcd_integer: "gcd ?r ?s=1"
    using coprime by (simp only: coprime_iff_gcd_eq_1)
  have gcd_cast: "int(gcd(nat(abs ?r))(nat(abs ?s)))=int 1"
    using gcd_integer by (simp only: gcd_int_def of_nat_1)
  have gcd_nat: "gcd(nat(abs ?r))(nat(abs ?s))=1"
    using gcd_cast by (simp only: of_nat_eq_iff)
  have direction: "is_direction ?r ?s"
    unfolding is_direction_def using gcd_nat positive by blast
  have scale: "\<And>p. ramified_weight l R S p=?g*ramified_weight l ?r ?s p"
  proof -
    fix p
    have expanded: "?g*ramified_weight l ?r ?s p=(?g*?r)*fst p+int l*(?g*?s)*int(snd p)"
      by (simp add: ramified_weight_def algebra_simps)
    have transported: "?g*ramified_weight l ?r ?s p=R*fst p+int l*S*int(snd p)"
      using expanded by (simp only: Re[symmetric] Se[symmetric])
    have scaled: "?g*ramified_weight l ?r ?s p=ramified_weight l R S p"
      using transported by (simp only: ramified_weight_def)
    show "ramified_weight l R S p=?g*ramified_weight l ?r ?s p"
      by (rule scaled[symmetric])
  qed
  have Pbound: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l ?r ?s p\<le>ramified_weight l ?r ?s E"
    using Pupper g by (simp only: scale; auto simp: mult_le_cancel_left_pos)
  have Qbound: "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l ?r ?s q\<le>ramified_weight l ?r ?s F"
    using Qupper g by (simp only: scale; auto simp: mult_le_cancel_left_pos)
  have Etop: "ramified_weight l ?r ?s E=ramified_weight_deg l ?r ?s P"
    by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use E Pbound in auto)
  have Ftop: "ramified_weight l ?r ?s F=ramified_weight_deg l ?r ?s Q"
    by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use F Qbound in auto)
  have gnz: "?g\<noteq>0" using g by arith
  have scaled_Ptie: "?g*ramified_weight l ?r ?s BP=?g*ramified_weight l ?r ?s E"
    using Ptie by (simp only: scale)
  have scaled_Qtie: "?g*ramified_weight l ?r ?s BQ=?g*ramified_weight l ?r ?s F"
    using Qtie by (simp only: scale)
  have BPE: "ramified_weight l ?r ?s BP=ramified_weight l ?r ?s E"
    using scaled_Ptie by (simp only: mult_left_cancel[OF gnz])
  have BQF: "ramified_weight l ?r ?s BQ=ramified_weight l ?r ?s F"
    using scaled_Qtie by (simp only: mult_left_cancel[OF gnz])
  have BPtop: "ramified_weight l ?r ?s BP=ramified_weight_deg l ?r ?s P"
    by (rule trans[OF BPE Etop])
  have BQtop: "ramified_weight l ?r ?s BQ=ramified_weight_deg l ?r ?s Q"
    by (rule trans[OF BQF Ftop])
  show ?thesis
    by (intro exI[where x="?r"] exI[where x="?s"] exI[where x="?g"] conjI;
        fact g Re Se direction r Etop Ftop BPtop BQtop)
qed
lemma ramified_common_rational_tilt_primitive_face:
  assumes l: "0<l" and rho: "0<rho"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and early: "t<(of_nat l*of_int(rho+sigma)::rat)"
    and E: "E\<in>ramified_pbw_support l P" and F: "F\<in>ramified_pbw_support l Q"
    and BP: "BP\<in>ramified_pbw_support l P" and BQ: "BQ\<in>ramified_pbw_support l Q"
    and Eweight: "ramified_weight l rho sigma E=VP" and Fweight: "ramified_weight l rho sigma F=VQ"
    and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
      (of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd E)"
    and Qfirst: "\<And>p. p\<in>ramified_pbw_support l Q \<Longrightarrow>
      (of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)\<le>of_int VQ-t*of_nat(snd F)"
    and BPtie:
      "(of_int(ramified_weight l rho sigma BP)::rat)-t*of_nat(snd BP)=of_int VP-t*of_nat(snd E)"
    and BQtie:
      "(of_int(ramified_weight l rho sigma BQ)::rat)-t*of_nat(snd BQ)=of_int VQ-t*of_nat(snd F)"
  shows "\<exists>r s::int. is_direction r s \<and> 0<r \<and>
    ramified_weight l r s E=ramified_weight_deg l r s P \<and>
    ramified_weight l r s F=ramified_weight_deg l r s Q \<and>
    ramified_weight l r s BP=ramified_weight_deg l r s P \<and>
    ramified_weight l r s BQ=ramified_weight_deg l r s Q"
proof -
  obtain R S where R: "0<R" and positive: "0<R+S"
    and Pbound: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l R S p\<le>ramified_weight l R S E"
    and Qbound: "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l R S q\<le>ramified_weight l R S F"
    and Etop: "ramified_weight l R S E=ramified_weight_deg l R S P"
    and Ftop: "ramified_weight l R S F=ramified_weight_deg l R S Q"
    and BPtop: "ramified_weight l R S BP=ramified_weight_deg l R S P"
    and BQtop: "ramified_weight l R S BQ=ramified_weight_deg l R S Q"
    using ramified_common_rational_tilt_integral_face[
      OF l rho P Q early E F BP BQ Eweight Fweight Pfirst Qfirst BPtie BQtie] by blast
  have Ptie: "ramified_weight l R S BP=ramified_weight l R S E" using BPtop Etop by simp
  have Qtie: "ramified_weight l R S BQ=ramified_weight l R S F" using BQtop Ftop by simp
  show ?thesis using ramified_common_integral_face_primitive[OF l R positive P Q E F _ _ Ptie Qtie]
    Pbound Qbound by blast
qed


lemma ramified_face_grade_min_of_order_max:
 fixes E p::"int\<times>nat"
 assumes l: "0<l" and r: "0<r" and positive: "0<r+s"
 and face: "ramified_weight l r s p=ramified_weight l r s E"
 and order: "snd p\<le>snd E"
 shows "fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
proof -
 have faceExpr: "r*fst p+int l*s*int(snd p)=r*fst E+int l*s*int(snd E)"
   using face by (simp only: ramified_weight_def)
 have zero: "(r*fst p+int l*s*int(snd p))-(r*fst E+int l*s*int(snd E))=0"
   by (simp only: faceExpr diff_self)
 have identity: "r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))-
 (int l*(r+s))*(int(snd E)-int(snd p))=
 (r*fst p+int l*s*int(snd p))-(r*fst E+int l*s*int(snd E))"
   by (simp add: algebra_simps)
 have factor: "r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))=
 (int l*(r+s))*(int(snd E)-int(snd p))" using identity zero by linarith
 have left: "0\<le>int l*(r+s)" using l positive by simp
 have right: "0\<le>int(snd E)-int(snd p)" using order by simp
 have product: "0\<le>(int l*(r+s))*(int(snd E)-int(snd p))"
   by (rule mult_nonneg_nonneg[OF left right])
 have scaled_grade: "0\<le>r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))"
   using product by (simp only: factor)
 have grade: "0\<le>(fst p-int l*int(snd p))-(fst E-int l*int(snd E))"
   using scaled_grade r by (simp only: zero_le_mult_iff; arith)
 show ?thesis using grade by arith
qed

lemma ramified_first_tilt_old_start_min_grade:
 fixes E::"int\<times>nat" and t::rat
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 and t: "0<t" and Eweight: "ramified_weight l rho sigma E=V"
 and oldTop: "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow>ramified_weight l rho sigma p\<le>V"
 and g: "0<g" and R: "rationalTiltRho l rho t=g*r" and S: "rationalTiltSigma l sigma t=g*s"
 and r: "0<r" and positive: "0<r+s"
 and Et: "ramified_weight l r s E=ramified_weight_deg l r s T"
 shows "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l r s p=ramified_weight_deg l r s T \<longrightarrow>
 fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
proof (intro ballI impI)
 fix p assume p: "p\<in>ramified_pbw_support l T" and top: "ramified_weight l r s p=ramified_weight_deg l r s T"
 have equal: "ramified_weight l r s p=ramified_weight l r s E" using top Et by simp
 have scale:
   "\<And>q. ramified_weight l (rationalTiltRho l rho t)(rationalTiltSigma l sigma t)q=g*ramified_weight l r s q"
   by (simp only: R S ramified_weight_def; simp add: algebra_simps)
 have tilted: "ramified_weight l (rationalTiltRho l rho t)(rationalTiltSigma l sigma t)p=
 ramified_weight l (rationalTiltRho l rho t)(rationalTiltSigma l sigma t)E"
   by (simp only: scale equal)
 have cast: "(of_int(ramified_weight l (rationalTiltRho l rho t)(rationalTiltSigma l sigma t)p)::rat)=
 of_int(ramified_weight l (rationalTiltRho l rho t)(rationalTiltSigma l sigma t)E)"
   by (rule arg_cong[OF tilted])
 have denominator: "0<snd(quotient_of t)" by (rule quotient_of_denom_pos')
 have nonzero: "(of_nat l*of_int(snd(quotient_of t))::rat)\<noteq>0" using l denominator by simp
 have tie: "(of_int(ramified_weight l rho sigma p)::rat)-t*of_nat(snd p)=of_int V-t*of_nat(snd E)"
   using cast nonzero by (simp only: rationalTilt_weight_scale; simp add: Eweight)
 have order: "snd p\<le>snd E"
   by (rule finiteSupport_tilted_face_order_le_old_start[where S="ramified_pbw_support l T"
 and w="ramified_weight l rho sigma" and V=V and M="snd E" and t=t and p=p, OF t oldTop p tie])
 show "fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
   by (rule ramified_face_grade_min_of_order_max[OF l r positive equal order])
qed

section \<open>Ramified Common First Tilt\<close>

lemma ramified_common_first_tilt_primitive_face:
 fixes E F BP BQ::"int\<times>nat" and t::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and t: "0<t" and early: "t<of_nat l*of_int(rho+sigma)"
 and E: "E\<in>ramified_pbw_support l P" and F: "F\<in>ramified_pbw_support l Q"
 and BP: "BP\<in>ramified_pbw_support l P" and BQ: "BQ\<in>ramified_pbw_support l Q"
 and Ew: "ramified_weight l rho sigma E=VP" and Fw: "ramified_weight l rho sigma F=VQ"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd E)"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int VQ-t*of_nat(snd F)"
 and Ptie: "of_int(ramified_weight l rho sigma BP)-t*of_nat(snd BP)=of_int VP-t*of_nat(snd E)"
 and Qtie: "of_int(ramified_weight l rho sigma BQ)-t*of_nat(snd BQ)=of_int VQ-t*of_nat(snd F)"
 shows "\<exists>r s::int. is_direction r s \<and>0<r \<and>(sigma\<le>0 \<longrightarrow>s<0) \<and>
 ramified_weight l r s E=ramified_weight_deg l r s P \<and>
 ramified_weight l r s F=ramified_weight_deg l r s Q \<and>
 ramified_weight l r s BP=ramified_weight_deg l r s P \<and>
 ramified_weight l r s BQ=ramified_weight_deg l r s Q \<and>
 (\<forall>p\<in>ramified_pbw_support l P. ramified_weight l r s p=ramified_weight_deg l r s P \<longrightarrow>
 fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
 (\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l r s q=ramified_weight_deg l r s Q \<longrightarrow>
 fst F-int l*int(snd F)\<le>fst q-int l*int(snd q))"
proof -
 obtain R S where Rd: "R=rationalTiltRho l rho t" and Sd: "S=rationalTiltSigma l sigma t"
 and R: "0<R" and sum: "0<R+S"
 and Pu: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l R S p\<le>ramified_weight l R S E"
 and Qu: "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l R S q\<le>ramified_weight l R S F"
 and EtR: "ramified_weight l R S E=ramified_weight_deg l R S P"
 and FtR: "ramified_weight l R S F=ramified_weight_deg l R S Q"
 and BPtR: "ramified_weight l R S BP=ramified_weight_deg l R S P"
 and BQtR: "ramified_weight l R S BQ=ramified_weight_deg l R S Q"
   using ramified_common_rational_tilt_integral_face[OF l rho P Q early E F BP BQ Ew Fw Pfirst Qfirst Ptie Qtie]
     by blast
 have Pur: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l R S p\<le>ramified_weight l R S E"
   using Pu by blast
 have Qur: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l R S q\<le>ramified_weight l R S F"
   using Qu by blast
 have Pt: "ramified_weight l R S BP=ramified_weight l R S E" using BPtR EtR by simp
 have Qt: "ramified_weight l R S BQ=ramified_weight l R S F" using BQtR FtR by simp
 obtain r s g where g: "0<g" and Rg: "R=g*r" and Sg: "S=g*s"
 and direction: "is_direction r s" and r: "0<r"
 and Et: "ramified_weight l r s E=ramified_weight_deg l r s P"
 and Ft: "ramified_weight l r s F=ramified_weight_deg l r s Q"
 and BPt: "ramified_weight l r s BP=ramified_weight_deg l r s P"
 and BQt: "ramified_weight l r s BQ=ramified_weight_deg l r s Q"
   using ramified_common_integral_face_primitive[OF l R sum P Q E F Pur Qur Pt Qt] by blast
 have RR: "rationalTiltRho l rho t=g*r" using Rd Rg by simp
 have SS: "rationalTiltSigma l sigma t=g*s" using Sd Sg by simp
 have sNeg: "s<0" if sigma: "sigma\<le>0"
 proof -
   obtain a b where quotient: "quotient_of t=(a,b)" by (cases "quotient_of t") auto
   have b: "0<b" by (rule quotient_of_denom_pos[OF quotient])
   have fraction: "t=of_int a/of_int b" by (rule quotient_of_div[OF quotient])
   have a: "0<a" using t b by (simp add: fraction zero_less_divide_iff)
   have product: "sigma*int l*b\<le>0" using sigma l b by (simp add: mult_le_0_iff)
   have Sneg: "S<0" using product a Sd by (simp add: rationalTiltSigma_def quotient)
   show ?thesis using Sneg Sg g by (simp add: mult_less_0_iff)
 qed
 have sumrs: "0<r+s" using direction by (simp add: is_direction_def)
 note Pmin = ramified_first_tilt_old_start_min_grade[OF l P t Ew Pold g RR SS r sumrs Et]
 note Qmin = ramified_first_tilt_old_start_min_grade[OF l Q t Fw Qold g RR SS r sumrs Ft]
 have negative: "sigma\<le>0 \<longrightarrow>s<0" using sNeg by blast
 show ?thesis
 proof (rule exI[where x=r], rule exI[where x=s], intro conjI)
   show "is_direction r s" by (rule direction)
   show "0<r" by (rule r)
   show "sigma\<le>0 \<longrightarrow>s<0" by (rule negative)
   show "ramified_weight l r s E=ramified_weight_deg l r s P" by (rule Et)
   show "ramified_weight l r s F=ramified_weight_deg l r s Q" by (rule Ft)
   show "ramified_weight l r s BP=ramified_weight_deg l r s P" by (rule BPt)
   show "ramified_weight l r s BQ=ramified_weight_deg l r s Q" by (rule BQt)
   show "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l r s p=ramified_weight_deg l r s P \<longrightarrow>
     fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)" by (rule Pmin)
   show "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l r s q=ramified_weight_deg l r s Q \<longrightarrow>
     fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)" by (rule Qmin)
 qed
qed

section \<open>Ramified Exact Weight Lower\<close>

lemma ramified_exact_pair_weight_sum_lower:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and exact: "laurent_comp P Q-laurent_comp Q P=id"
    and BP: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (B n)"
    and CQ: "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (C m)"
    and Pupper: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow> rho*B n+int l*sigma*int n\<le>A"
    and Qupper: "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow> rho*C m+int l*sigma*int m\<le>D"
  shows "int l*(rho+sigma)\<le>A+D"
proof (rule ccontr)
  assume bad: "\<not>int l*(rho+sigma)\<le>A+D"
  let ?A = "int l*(rho+sigma)-D"
  have enlarged: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow> rho*B n+int l*sigma*int n\<le>?A"
  proof -
    fix n assume member: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    show "rho*B n+int l*sigma*int n\<le>?A" using Pupper[OF member] bad by arith
  qed
  have weight: "?A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma (0,0)"
    by (simp add: ramified_weight_def)
  have nonzero: "Poly_Mapping.lookup (Poly_Mapping.lookup
    (ramified_pbw_coeffs l (laurent_comp P Q-laurent_comp Q P)) 0) 0\<noteq>0"
    by (simp only: exact ramified_pbw_coeffs_one_coeff_at_origin[OF l]; simp)
  obtain n m where n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    and equality: "rho*B n+int l*sigma*int n=?A"
    using ramified_pbw_coeffs_commutator_first_weight_survivor[
      OF l rho positive P Q BP CQ enlarged Qupper weight nonzero] by blast
  show False using equality Pupper[OF n] bad by arith
qed

lemma ramified_exact_pair_weightDeg_sum_lower:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and exact: "laurent_comp P Q-laurent_comp Q P=id"
  shows "int l*(rho+sigma)\<le>ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q"
proof -
  have Pupper: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
    rho*ramified_pbw_top_laurent l P n+int l*sigma*int n\<le>ramified_weight_deg l rho sigma P"
    using ramified_weight_deg_upper[OF ramified_pbw_top_laurent_support]
    by (simp add: ramified_weight_def)
  have Qupper: "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
    rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m\<le>ramified_weight_deg l rho sigma Q"
    using ramified_weight_deg_upper[OF ramified_pbw_top_laurent_support]
    by (simp add: ramified_weight_def)
  show ?thesis by (rule ramified_exact_pair_weight_sum_lower[
    OF l rho positive P Q exact ramified_pbw_top_laurent_upper ramified_pbw_top_laurent_upper Pupper Qupper])
qed

lemma ramified_exact_pair_parallel_new_weight_nonzero:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and exact: "laurent_comp Q P-laurent_comp P Q=id"
    and Eorder: "0<snd E"
    and parallel: "int(snd E)*fst F=int(snd F)*fst E"
    and Etop: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
    and Ftop: "ramified_weight l rho sigma F=ramified_weight_deg l rho sigma Q"
  shows "ramified_weight l rho sigma E\<noteq>0"
proof
  assume zero: "ramified_weight l rho sigma E=0"
  have scaled: "rho*(int(snd E)*fst F)=rho*(int(snd F)*fst E)"
    by (rule arg_cong[OF parallel])
  have ratio: "int(snd E)*ramified_weight l rho sigma F=int(snd F)*ramified_weight l rho sigma E"
    using scaled by (simp add: ramified_weight_def algebra_simps)
  have Fzero: "ramified_weight l rho sigma F=0" using ratio Eorder zero by simp
  have lower:
    "int l*(rho+sigma)\<le>ramified_weight_deg l rho sigma Q+ramified_weight_deg l rho sigma P"
    by (rule ramified_exact_pair_weightDeg_sum_lower[OF l rho positive Q P exact])
  have step: "0<int l*(rho+sigma)" using l positive by simp
  show False using lower step by (simp only: Etop[symmetric] Ftop[symmetric] zero Fzero; arith)
qed

section \<open>Ramified Canonical Face Min\<close>

lemma exists_ramified_canonical_face_start:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "ramified_pbw_support l T\<noteq>{}"
  shows "\<exists>A N. N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    (\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A) \<and>
    rho*ramified_pbw_top_laurent l T N+int l*sigma*int N=A \<and>
    (\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A \<longrightarrow> N\<le>j) \<and>
    ramified_pbw_top_laurent l T N\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) N) \<and>
    ramified_weight_deg l rho sigma T=A"
proof -
  obtain A p where p: "p\<in>ramified_pbw_support l T" "ramified_weight l rho sigma p=A"
    and upper: "\<forall>q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q\<le>A"
    using exists_ramified_pbw_support_max_weight[OF assms(4), of rho sigma] by blast
  let ?F = "{q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q=A}"
  let ?O = "image snd ?F"
  have fin: "finite ?O" by (simp add: ramified_pbw_support_finite)
  have ne: "?O\<noteq>{}" using p by blast
  obtain q where q: "q\<in>?F" "snd q=Min ?O"
    using Min_in[OF fin ne] by (elim imageE) auto
  let ?N = "snd q"
  have key: "?N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    using q(1) by (auto simp: ramified_pbw_support_def)
  have qi: "fst q\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) ?N)"
    using q(1) by (auto simp: ramified_pbw_support_def)
  have low: "fst q\<le>ramified_pbw_top_laurent l T ?N"
    using laurent_top_exponent_upper[OF qi] by (simp add: ramified_pbw_top_laurent_def)
  have top: "(ramified_pbw_top_laurent l T ?N,?N)\<in>ramified_pbw_support l T"
    by (rule ramified_pbw_top_laurent_support[OF key])
  have high: "rho*ramified_pbw_top_laurent l T ?N\<le>rho*fst q"
    using upper top q(1) by (auto simp: ramified_weight_def)
  have equal: "ramified_pbw_top_laurent l T ?N=fst q"
    using high low assms(3) by simp
  have topA: "rho*ramified_pbw_top_laurent l T ?N+int l*sigma*int ?N=A"
    using q(1) by (simp add: equal ramified_weight_def)
  have allupper: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A"
  proof (intro ballI)
    fix j assume "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    then have "(ramified_pbw_top_laurent l T j,j)\<in>ramified_pbw_support l T"
      by (rule ramified_pbw_top_laurent_support)
    then show "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A"
      using upper by (auto simp: ramified_weight_def)
  qed
  have minN: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A \<longrightarrow> ?N\<le>j"
  proof (intro ballI impI)
    fix j assume j: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
      "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A"
    have "j\<in>?O" using ramified_pbw_top_laurent_support[OF j(1)] j(2)
      by (force simp: ramified_weight_def)
    then show "?N\<le>j" using Min_le[OF fin] q(2) by metis
  qed
  have degree: "ramified_weight_deg l rho sigma T=A"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use p upper in blast)+
  show ?thesis
    by (rule exI[where x=A], rule exI[where x="?N"], intro conjI)
       (rule key allupper topA minN ramified_pbw_top_laurent_mem[OF key] degree)+
qed

section \<open>Ramified Common Face Ratio\<close>

lemma ramified_exact_pair_parallel_top_weights_positive_ratio:
 fixes E F::"int\<times>nat" and d n::nat
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Epos: "0<snd E"
 and old: "int(snd E)*fst F=int(snd F)*fst E"
 and Et: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
 and Ft: "ramified_weight l rho sigma F=ramified_weight_deg l rho sigma Q"
 and d: "0<d" and n: "0<n"
 and order: "int(snd E)*int n=int(snd F)*int d"
 shows "0<ramified_weight_deg l rho sigma P \<and>0<ramified_weight_deg l rho sigma Q \<and>
 ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
proof -
 let ?EP="ramified_weight l rho sigma E" let ?FQ="ramified_weight l rho sigma F"
 have scaled: "rho*(int(snd E)*fst F)=rho*(int(snd F)*fst E)" by (rule arg_cong[OF old])
 have ratio: "int(snd E)*?FQ=int(snd F)*?EP"
   using scaled by (simp add: ramified_weight_def algebra_simps)
 have EZ: "0<int(snd E)" using Epos by simp
 have Fpos: "0<snd F"
 proof (rule ccontr)
   assume "\<not>0<snd F" then have zero: "snd F=0" by simp
   have "0<int(snd E)*int n" using EZ n by simp
   then show False using order zero by simp
 qed
 have FZ: "0<int(snd F)" using Fpos by simp
 have step: "0<int l*(rho+sigma)" using l positive by simp
 have bound: "int l*(rho+sigma)\<le>?FQ+?EP"
   using ramified_exact_pair_weightDeg_sum_lower[OF l rho positive Q P exact] Et Ft by simp
 have EP: "0<?EP"
 proof (rule ccontr)
   assume "\<not>0<?EP" then have nonpos: "?EP\<le>0" by simp
   have product: "int(snd F)*?EP\<le>0" using FZ nonpos by (simp add: mult_le_0_iff)
   have scaled: "int(snd E)*?FQ\<le>0" using product by (simp only: ratio)
   have Fnonpos: "?FQ\<le>0" using scaled EZ by (simp only: mult_le_0_iff; arith)
   show False using bound step nonpos Fnonpos by arith
 qed
 have FQ: "0<?FQ"
 proof -
   have product: "0<int(snd F)*?EP" using FZ EP by simp
   have scaled: "0<int(snd E)*?FQ" using product by (simp only: ratio)
   show ?thesis using scaled EZ by (simp only: zero_less_mult_iff; arith)
 qed
 have factor: "int(snd E)*(?FQ*int d)=int(snd E)*(?EP*int n)"
 proof -
   have "int(snd E)*(?FQ*int d)=(int(snd E)*?FQ)*int d" by (simp add: algebra_simps)
   also have "\<dots>=(int(snd F)*?EP)*int d" by (simp only: ratio)
   also have "\<dots>=?EP*(int(snd F)*int d)" by (simp add: algebra_simps)
   also have "\<dots>=?EP*(int(snd E)*int n)" by (simp only: order[symmetric])
   also have "\<dots>=int(snd E)*(?EP*int n)" by (simp add: algebra_simps)
   finally show ?thesis .
 qed
 have newRatio: "?FQ*int d=?EP*int n" using factor EZ by simp
 show ?thesis using EP FQ newRatio by (simp only: Et Ft)
qed

section \<open>Ramified Corner Grade Barrier\<close>

lemma ramified_corner_top_weights_below_steps:
 fixes l rho sigma d n h wP wQ::int
 assumes l: "0<l" and sum: "0<rho+sigma" and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and positive: "0<wP" and corner: "wP=d*(rho*(l*h-1)+l*sigma*h)"
 and ratio: "wQ*d=wP*n" and step: "wP+wQ=l*(rho+sigma)"
 shows "wP<rho \<and> wQ<rho \<and> wP<l*(rho+sigma) \<and> wQ<l*(rho+sigma)"
proof -
 let ?W="rho*(l*h-1)+l*sigma*h"
 have dp: "0<d" and np: "0<n" using d n by arith+
 have W: "0<?W" using positive corner dp by (simp only: zero_less_mult_iff) auto
 have product: "(wQ-n*?W)*d=0" using corner ratio by Groebner_Basis.algebra
 have Qweight: "wQ=n*?W" using product dp by (simp only: mult_eq_0_iff) auto
 have combined: "l*(rho+sigma)=(d+n)*?W" using corner Qweight step by Groebner_Basis.algebra
 have rho_equation: "rho=(h*(d+n)-1)*?W" using combined by Groebner_Basis.algebra
 have sum_positive: "0\<le>d+n" using d n by arith
 have twice: "2*(d+n)\<le>h*(d+n)" by (rule mult_right_mono[OF h sum_positive])
 have dbound: "d<h*(d+n)-1" and nbound: "n<h*(d+n)-1" using twice d n by arith+
 have Pbelow: "d*?W<(h*(d+n)-1)*?W" by (rule mult_strict_right_mono[OF dbound W])
 have Qbelow: "n*?W<(h*(d+n)-1)*?W" by (rule mult_strict_right_mono[OF nbound W])
 have Qpos: "0<wQ" using Qweight mult_pos_pos[OF np W] by simp
 have Psmall: "wP<rho" using Pbelow corner rho_equation by linarith
 have Qsmall: "wQ<rho" using Qbelow Qweight rho_equation by linarith
 show ?thesis using Psmall Qsmall positive Qpos step by linarith
qed

lemma ramified_nonnegative_nonorigin_weight_lower:
 fixes p::"int\<times>nat"
 assumes rho: "0<rho" and sum: "0<rho+sigma"
 and grade: "0\<le>fst p-int l*int(snd p)" and other: "p\<noteq>(0,0)"
 shows "rho\<le>ramified_weight l rho sigma p \<or> int l*(rho+sigma)\<le>ramified_weight l rho sigma p"
proof (cases "snd p=0")
 case True
 have x: "0<fst p" using grade other True by (auto simp: prod_eq_iff; arith)
 have rho_nonnegative: "0\<le>rho" using rho by arith
 have x_lower: "0\<le>fst p-1" using x by arith
 have product: "0\<le>rho*(fst p-1)" by (rule mult_nonneg_nonneg[OF rho_nonnegative x_lower])
 have normalized_product: "0\<le>rho*fst p-rho"
   using product by (simp only: right_diff_distrib mult_1_right)
 have weighted: "ramified_weight l rho sigma p=rho*fst p"
   using True by (simp add: ramified_weight_def)
 show ?thesis by (rule disjI1)
   (use normalized_product in \<open>simp only: weighted; linarith\<close>)
next
 case False
 have order: "0\<le>int(snd p)-1" using False by arith
 have p1: "0\<le>rho*(fst p-int l*int(snd p))" by (rule mult_nonneg_nonneg) (use rho grade in auto)
 have p2: "0\<le>int l*(int(snd p)-1)" by (rule mult_nonneg_nonneg) (use order in auto)
 have p3: "0\<le>(rho+sigma)*(int l*(int(snd p)-1))" by (rule mult_nonneg_nonneg) (use sum p2 in auto)
 have identity: "ramified_weight l rho sigma p-int l*(rho+sigma)=
   rho*(fst p-int l*int(snd p))+(rho+sigma)*(int l*(int(snd p)-1))"
   unfolding ramified_weight_def by Groebner_Basis.algebra
 show ?thesis by (rule disjI2) (use identity p1 p3 in linarith)
qed

lemma ramified_corner_first_step_nonnegative_only_origin:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and top: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
 and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and first: "fst E=int d*(int h*int l-1)" and second: "snd E=d*h"
 and positive: "0<ramified_weight_deg l rho sigma P"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and step: "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q=int l*(rho+sigma)"
 shows "(\<forall>p\<in>ramified_pbw_support l P. 0\<le>fst p-int l*int(snd p)\<longrightarrow>p=(0,0)) \<and>
   (\<forall>q\<in>ramified_pbw_support l Q. 0\<le>fst q-int l*int(snd q)\<longrightarrow>q=(0,0))"
proof -
 have corner: "ramified_weight_deg l rho sigma P=int d*(rho*(int l*int h-1)+int l*sigma*int h)"
   using top by (simp add: ramified_weight_def first second algebra_simps)
 have bounds: "ramified_weight_deg l rho sigma P<rho \<and> ramified_weight_deg l rho sigma Q<rho \<and>
   ramified_weight_deg l rho sigma P<int l*(rho+sigma) \<and> ramified_weight_deg l rho sigma Q<int l*(rho+sigma)"
   by (rule ramified_corner_top_weights_below_steps[where l="int l" and d="int d" and n="int n" and h="int h", OF _ sum _ _ _ positive corner ratio step])
     (use l d n h in auto)
 have only: "p=(0,0)" if carrier: "T\<in>ramified_operator_algebra l"
   and small:
     "ramified_weight_deg l rho sigma T<rho" "ramified_weight_deg l rho sigma T<int l*(rho+sigma)"
   and member: "p\<in>ramified_pbw_support l T" and grade: "0\<le>fst p-int l*int(snd p)" for T p
 proof (rule ccontr)
   assume other: "p\<noteq>(0,0)"
   have lower: "rho\<le>ramified_weight l rho sigma p \<or> int l*(rho+sigma)\<le>ramified_weight l rho sigma p"
     by (rule ramified_nonnegative_nonorigin_weight_lower[OF rho sum grade other])
   have upper: "ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
     by (rule ramified_weight_deg_upper[OF member])
   show False using small lower upper by arith
 qed
 show ?thesis using only[OF P] only[OF Q] bounds by blast
qed

lemma ramified_corner_exact_pair_weight_sum_strict:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and top: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
 and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and first: "fst E=int d*(int h*int l-1)" and second: "snd E=d*h"
 and positive: "0<ramified_weight_deg l rho sigma P"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 shows "int l*(rho+sigma)<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q"
proof -
 have lower: "int l*(rho+sigma)\<le>ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q"
   using ramified_exact_pair_weightDeg_sum_lower[OF l rho sum Q P exact] by (simp only: add.commute)
 have unequal:
   "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q\<noteq>int l*(rho+sigma)"
 proof
   assume equal: "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q=int l*(rho+sigma)"
   have only: "(\<forall>p\<in>ramified_pbw_support l P. 0\<le>fst p-int l*int(snd p)\<longrightarrow>p=(0,0)) \<and>
     (\<forall>q\<in>ramified_pbw_support l Q. 0\<le>fst q-int l*int(snd q)\<longrightarrow>q=(0,0))"
     by (rule ramified_corner_first_step_nonnegative_only_origin[OF l rho sum P Q top d n h first second positive ratio equal])
   show False
     using only ramified_exact_pair_has_nonorigin_nonnegative_grade_point[OF l P Q exact] by blast
 qed
 show ?thesis using lower unequal by arith
qed

section \<open>Ramified Canonical Face Start Pair\<close>

lemma exists_ramified_exact_pair_canonical_face_starts:
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp P Q-laurent_comp Q P=id"
 shows "\<exists>N M. N\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<and>
 M\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<and>
 ramified_weight l rho sigma(ramified_pbw_top_laurent l P N,N)=ramified_weight_deg l rho sigma P \<and>
 ramified_weight l rho sigma(ramified_pbw_top_laurent l Q M,M)=ramified_weight_deg l rho sigma Q \<and>
 (\<forall>a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P).
 ramified_weight l rho sigma(ramified_pbw_top_laurent l P a,a)=ramified_weight_deg l rho sigma P \<longrightarrow>N\<le>a) \<and>
 (\<forall>b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q).
 ramified_weight l rho sigma(ramified_pbw_top_laurent l Q b,b)=ramified_weight_deg l rho sigma Q \<longrightarrow>M\<le>b) \<and>
 (0<N \<longrightarrow> ((of_nat N*of_int(ramified_pbw_top_laurent l Q M)-
 of_nat M*of_int(ramified_pbw_top_laurent l P N)::complex)\<noteq>0 \<longleftrightarrow>
 N+M=1 \<and> ramified_pbw_top_laurent l P N+ramified_pbw_top_laurent l Q M=int l))"
proof -
 have PS: "ramified_pbw_support l P\<noteq>{}" and QS: "ramified_pbw_support l Q\<noteq>{}"
   using ramified_exact_pair_support_nonempty[OF l P Q exact] by blast+
 obtain A N where N: "N\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and Pu: "\<forall>a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P).
 rho*ramified_pbw_top_laurent l P a+int l*sigma*int a\<le>A"
 and Nt: "rho*ramified_pbw_top_laurent l P N+int l*sigma*int N=A"
 and Nm: "\<forall>a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P).
 rho*ramified_pbw_top_laurent l P a+int l*sigma*int a=A \<longrightarrow>N\<le>a"
 and Ni:
   "ramified_pbw_top_laurent l P N\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l P)N)"
 and Pd: "ramified_weight_deg l rho sigma P=A"
   using exists_ramified_canonical_face_start[OF l P rho PS, where sigma=sigma] by blast
 obtain D M where M: "M\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q)"
 and Qu: "\<forall>b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q).
 rho*ramified_pbw_top_laurent l Q b+int l*sigma*int b\<le>D"
 and Mt: "rho*ramified_pbw_top_laurent l Q M+int l*sigma*int M=D"
 and Mm: "\<forall>b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q).
 rho*ramified_pbw_top_laurent l Q b+int l*sigma*int b=D \<longrightarrow>M\<le>b"
 and Mi:
   "ramified_pbw_top_laurent l Q M\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l Q)M)"
 and Qd: "ramified_weight_deg l rho sigma Q=D"
   using exists_ramified_canonical_face_start[OF l Q rho QS, where sigma=sigma] by blast
 have criterion: "(of_nat N*of_int(ramified_pbw_top_laurent l Q M)-
 of_nat M*of_int(ramified_pbw_top_laurent l P N)::complex)\<noteq>0 \<longleftrightarrow>
 N+M=1 \<and> ramified_pbw_top_laurent l P N+ramified_pbw_top_laurent l Q M=int l"
 if pos: "0<N"
 proof -
   obtain n where Ns: "N=Suc n" using pos by (cases N) auto
   have upperP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
      rho*ramified_pbw_top_laurent l P a+int l*sigma*int a\<le>A" using Pu by blast
   have upperQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
      rho*ramified_pbw_top_laurent l Q b+int l*sigma*int b\<le>D" using Qu by blast
   have minP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
      rho*ramified_pbw_top_laurent l P a+int l*sigma*int a=A \<Longrightarrow>Suc n\<le>a"
      using Nm Ns by blast
   have minQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
      rho*ramified_pbw_top_laurent l Q b+int l*sigma*int b=D \<Longrightarrow>M\<le>b"
      using Mm by blast
   note result = ramified_exact_pair_face_start_nonparallel_iff_constant
     [OF l rho positive P Q exact N[unfolded Ns] M ramified_pbw_top_laurent_upper
       ramified_pbw_top_laurent_upper upperP upperQ minP minQ Nt[unfolded Ns] Mt Ni[unfolded Ns] Mi]
   have natEq: "n+M=0 \<longleftrightarrow>Suc n+M=1" by arith
   show ?thesis using result by (simp only: Ns natEq)
 qed
 show ?thesis
   by (rule exI[where x=N], rule exI[where x=M])
     (use N M Nt Mt Nm Mm Pd Qd criterion in \<open>auto simp: ramified_weight_def\<close>)
qed

section \<open>Ramified Unequal Slope Geometry\<close>

lemma ramified_new_face_point_not_parallel_to_old_mate:
  fixes e g f a b :: int and N n M :: nat
  assumes M: "0<M" and below: "n<N"
    and old: "int N*f=int M*e" and face: "a*e+b*int N=a*g+b*int n"
    and weight: "a*e+b*int N\<noteq>0"
  shows "int n*f\<noteq>int M*g"
proof
  assume new: "int n*f=int M*g"
  have cross: "int M*(int N*g-int n*e)=0"
  proof -
    have "int M*(int N*g-int n*e)=int N*(int M*g)-int n*(int M*e)"
      by (simp add: algebra_simps)
    also have "\<dots>=int N*(int n*f)-int n*(int N*f)" by (simp only: old[symmetric] new[symmetric])
    also have "\<dots>=0" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have aligned: "int N*g=int n*e" using cross M by simp
  have factor: "(int N-int n)*(a*e+b*int N)=0"
  proof -
    have "(int N-int n)*(a*e+b*int N)=
      int N*((a*e+b*int N)-(a*g+b*int n))+a*(int N*g-int n*e)"
      by (simp add: algebra_simps)
    also have "\<dots>=0" by (simp only: face aligned diff_self mult_zero_right add_0)
    finally show ?thesis .
  qed
  have different: "int N-int n\<noteq>0" using below by simp
  show False using factor different weight by simp
qed

section \<open>Ramified Unequal Face Exclusion\<close>

lemma ramified_exact_pair_no_unequal_first_face:
 fixes E F::"int\<times>nat"
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and order: "2\<le>snd F" and old: "int(snd E)*fst F=int(snd F)*fst E"
 and Et: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
 and Ft: "ramified_weight l rho sigma F=ramified_weight_deg l rho sigma Q"
 and n0: "n0\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and n0t:
   "ramified_weight l rho sigma(ramified_pbw_top_laurent l P n0,n0)=ramified_weight_deg l rho sigma P"
 and below: "n0<snd E"
 and singleton: "\<And>u. u\<in>ramified_pbw_support l Q \<Longrightarrow>
 ramified_weight l rho sigma u=ramified_weight_deg l rho sigma Q \<Longrightarrow>u=F"
 shows False
proof -
 obtain M N where M: "M\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q)"
 and N: "N\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and Mt:
   "ramified_weight l rho sigma(ramified_pbw_top_laurent l Q M,M)=ramified_weight_deg l rho sigma Q"
 and Nt:
   "ramified_weight l rho sigma(ramified_pbw_top_laurent l P N,N)=ramified_weight_deg l rho sigma P"
 and minN: "\<forall>a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P).
 ramified_weight l rho sigma(ramified_pbw_top_laurent l P a,a)=ramified_weight_deg l rho sigma P \<longrightarrow>N\<le>a"
 and criterion: "0<M \<longrightarrow>((of_nat M*of_int(ramified_pbw_top_laurent l P N)-
 of_nat N*of_int(ramified_pbw_top_laurent l Q M)::complex)\<noteq>0 \<longleftrightarrow>
 M+N=1 \<and> ramified_pbw_top_laurent l Q M+ramified_pbw_top_laurent l P N=int l)"
   using exists_ramified_exact_pair_canonical_face_starts[OF l rho positive Q P exact] by blast
 have JF: "(ramified_pbw_top_laurent l Q M,M)=F"
   by (rule singleton[OF ramified_pbw_top_laurent_support[OF M] Mt])
 have Meq: "M=snd F" and Jeq: "ramified_pbw_top_laurent l Q M=fst F"
   using arg_cong[OF JF, where f=snd] arg_cong[OF JF, where f=fst] by simp_all
 have Nlt: "N<snd E" using minN n0 n0t below by auto
 have Epos: "0<snd E" using Nlt by arith
 have Mpos: "0<M" using Meq order by arith
 have W: "ramified_weight l rho sigma E\<noteq>0"
   by (rule ramified_exact_pair_parallel_new_weight_nonzero[OF l rho positive P Q exact Epos old Et Ft])
 have face: "rho*fst E+(int l*sigma)*int(snd E)=
 rho*ramified_pbw_top_laurent l P N+(int l*sigma)*int N"
   using Et Nt by (simp add: ramified_weight_def)
 have weight: "rho*fst E+(int l*sigma)*int(snd E)\<noteq>0"
   using W by (simp add: ramified_weight_def)
 have oldM: "int(snd E)*fst F=int M*fst E" using old Meq by simp
 have detZ: "int N*fst F\<noteq>int M*ramified_pbw_top_laurent l P N"
   by (rule ramified_new_face_point_not_parallel_to_old_mate[OF Mpos Nlt oldM face weight])
 have z: "int M*ramified_pbw_top_laurent l P N-int N*fst F\<noteq>0" using detZ by arith
 have cast: "(of_int(int M*ramified_pbw_top_laurent l P N-int N*fst F)::complex)\<noteq>0"
   using z by (simp only: of_int_eq_0_iff; simp)
 have detC: "(of_nat M*of_int(ramified_pbw_top_laurent l P N)-
 of_nat N*of_int(ramified_pbw_top_laurent l Q M)::complex)\<noteq>0"
   using cast by (simp only: Jeq of_int_diff of_int_mult of_int_of_nat_eq; simp)
 have "M+N=1" using criterion Mpos detC by blast
 then show False using order Meq by arith
qed

section \<open>Ramified First Slope Alignment\<close>

lemma ramified_exact_pair_no_earlier_first_slope:
 fixes E F B::"int\<times>nat" and tP tQ::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and positive: "0<tP" and early: "tP<of_nat l*of_int(rho+sigma)" and before: "tP<tQ"
 and order: "2\<le>snd F" and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BP: "B\<in>ramified_pbw_support l P" and lower: "snd B<snd E"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
 and Btie: "of_int(ramified_weight l rho sigma B)-tP*of_nat(snd B)=of_int VP-tP*of_nat(snd E)"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
 shows False
proof -
 let ?r="rationalTiltRho l rho tP" let ?s="rationalTiltSigma l sigma tP"
 have rpos: "0<?r" by (rule rationalTilt_rho_pos[OF l rho])
 have sumpos: "0<?r+?s" by (rule rationalTilt_sum_pos[OF early])
 have Ptilt: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>
 of_int(ramified_weight l rho sigma E)-tP*of_nat(snd E)"
   using Pfirst Eold by simp
 have nonneg: "0\<le>tP" and le: "tP\<le>tQ" using positive before by simp_all
 have Qtilt: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tP*of_nat(snd q)\<le>
 of_int(ramified_weight l rho sigma F)-tP*of_nat(snd F)"
   using finiteSupport_before_first_slope_bound[where S="ramified_pbw_support l Q"
 and w="ramified_weight l rho sigma" and V=VQ and M="snd F" and t=tP and tFirst=tQ,
 OF nonneg le Qold Qfirst] Fold by simp
 have Pu: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l ?r ?s p\<le>ramified_weight l ?r ?s E"
   by (rule rationalTilt_support_bound[OF l Ptilt])
 have Qu: "\<forall>q\<in>ramified_pbw_support l Q. ramified_weight l ?r ?s q\<le>ramified_weight l ?r ?s F"
   by (rule rationalTilt_support_bound[OF l Qtilt])
 have Et: "ramified_weight l ?r ?s E=ramified_weight_deg l ?r ?s P"
   by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use EP Pu in auto)
 have Ft: "ramified_weight l ?r ?s F=ramified_weight_deg l ?r ?s Q"
   by (rule sym, rule ramified_weight_deg_eq_of_attained_upper) (use FQ Qu in auto)
 have Bt: "ramified_weight l ?r ?s B=ramified_weight_deg l ?r ?s P"
 proof -
   have cast: "(of_int(ramified_weight l ?r ?s B)::rat)=of_int(ramified_weight l ?r ?s E)"
     by (simp only: rationalTilt_weight_scale Eold Btie)
   have "ramified_weight l ?r ?s B=ramified_weight l ?r ?s E" using cast by simp
   then show ?thesis using Et by simp
 qed
 have Pdegree:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l ?r ?s p\<le>ramified_weight_deg l ?r ?s P"
   using Pu Et by simp
 have canonical: "snd B\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<and>
 ramified_weight l ?r ?s(ramified_pbw_top_laurent l P(snd B),snd B)=ramified_weight_deg l ?r ?s P"
   using ramified_face_point_top_laurent_at_order[OF rpos BP Bt Pdegree] by blast
 have singleton: "\<And>u. u\<in>ramified_pbw_support l Q \<Longrightarrow>
 ramified_weight l ?r ?s u=ramified_weight_deg l ?r ?s Q \<Longrightarrow>u=F"
 proof -
   fix u assume u: "u\<in>ramified_pbw_support l Q"
     and top: "ramified_weight l ?r ?s u=ramified_weight_deg l ?r ?s Q"
   have tie: "ramified_weight l ?r ?s u=ramified_weight l ?r ?s F" using top Ft by simp
   show "u=F"
     by (rule rationalTilt_before_first_slope_singleton[OF l rho positive before Fold Qold Qfirst u tie])
 qed
 show False
   by (rule ramified_exact_pair_no_unequal_first_face[OF l rpos sumpos P Q exact order old Et Ft _ _ lower singleton])
   (use canonical in blast)+
qed

section \<open>Ramified First Slope Symmetry\<close>

lemma ramifiedPBWCoeffs_neg:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_coeffs l (-T)=-ramified_pbw_coeffs l T"
proof -
 have neg: "-T=normal_smult (-1) T" by (simp only: normal_smult_minus_one)
 show ?thesis by (rule poly_mapping_eqI, rule poly_mapping_eqI)
   (simp add: neg ramified_pbw_coeffs_smult[OF l T] laurent_smult_lookup)
qed

lemma ramifiedPBWSupport_neg:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_support l (-T)=ramified_pbw_support l T"
 by (auto simp: ramified_pbw_support_def ramifiedPBWCoeffs_neg[OF l T] Poly_Mapping.in_keys_iff)

lemma ramified_exact_pair_no_later_first_slope:
 fixes E F B::"int\<times>nat" and tP tQ::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and positive: "0<tQ" and early: "tQ<of_nat l*of_int(rho+sigma)" and before: "tQ<tP"
 and order: "2\<le>snd E" and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BQ: "B\<in>ramified_pbw_support l Q" and lower: "snd B<snd F"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
 and Btie: "of_int(ramified_weight l rho sigma B)-tQ*of_nat(snd B)=of_int VQ-tQ*of_nat(snd F)"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
 shows False
proof -
 have minusP: "-P\<in>ramified_operator_algebra l"
   using ramified_algebra_smult[OF P, where c="-1"] by (simp only: normal_smult_minus_one)
 have Qlinear: "laurent_linear Q" by (rule ramified_operator_algebra_linear[OF Q])
 have reverse: "laurent_comp (-P) Q-laurent_comp Q (-P)=id"
 proof -
   have left: "laurent_comp (-P) Q= -laurent_comp P Q"
     using laurent_comp_smult_left[where c="-1" and T=P and U=Q]
     by (simp only: normal_smult_minus_one)
   have right: "laurent_comp Q (-P)= -laurent_comp Q P"
     using laurent_comp_smult_right[OF Qlinear, where c="-1" and U=P]
     by (simp only: normal_smult_minus_one)
   have "laurent_comp (-P) Q-laurent_comp Q (-P)=laurent_comp Q P-laurent_comp P Q"
     by (simp only: left right) (simp add: algebra_simps)
   then show ?thesis using exact by simp
 qed
 have support: "ramified_pbw_support l (-P)=ramified_pbw_support l P"
   by (rule ramifiedPBWSupport_neg[OF l P])
 have Eneg: "E\<in>ramified_pbw_support l (-P)" using EP by (simp only: support)
 have oldReverse: "int(snd F)*fst E=int(snd E)*fst F" using old by simp
 have negOld: "\<And>p. p\<in>ramified_pbw_support l (-P) \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
   using Pold by (simp only: support)
 have negFirst: "\<And>p. p\<in>ramified_pbw_support l (-P) \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
   using Pfirst by (simp only: support)
 show False by (rule ramified_exact_pair_no_earlier_first_slope[OF l rho Q minusP reverse
 positive early before order oldReverse FQ Eneg BQ lower Fold Eold Qfirst Btie negOld negFirst])
qed

section \<open>Ramified Common First Slope\<close>

lemma ramified_exact_pair_first_slopes_equal_of_one_early:
 fixes E F BP BQ::"int\<times>nat" and tP tQ::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and tP: "0<tP" and tQ: "0<tQ"
 and early: "tP<of_nat l*of_int(rho+sigma) \<or>tQ<of_nat l*of_int(rho+sigma)"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F"
 and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BP: "BP\<in>ramified_pbw_support l P" and BQ: "BQ\<in>ramified_pbw_support l Q"
 and Plower: "snd BP<snd E" and Qlower: "snd BQ<snd F"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
 and Ptie: "of_int(ramified_weight l rho sigma BP)-tP*of_nat(snd BP)=of_int VP-tP*of_nat(snd E)"
 and Qtie: "of_int(ramified_weight l rho sigma BQ)-tQ*of_nat(snd BQ)=of_int VQ-tQ*of_nat(snd F)"
 shows "tP=tQ"
proof (rule ccontr)
 assume ne: "tP\<noteq>tQ"
 consider (less) "tP<tQ" | (greater) "tQ<tP" using ne by arith
 then show False
 proof cases
   case less
   have earlyP: "tP<of_nat l*of_int(rho+sigma)" using early less by auto
   show False by (rule ramified_exact_pair_no_earlier_first_slope[OF l rho P Q exact
     tP earlyP less Forder old EP FQ BP Plower Eold Fold Pfirst Ptie Qold Qfirst])
 next
   case greater
   have earlyQ: "tQ<of_nat l*of_int(rho+sigma)" using early greater by auto
   show False by (rule ramified_exact_pair_no_later_first_slope[OF l rho P Q exact
     tQ earlyQ greater Eorder old EP FQ BQ Qlower Eold Fold Qfirst Qtie Pold Pfirst])
 qed
qed

lemma ramified_exact_pair_first_slopes_equal:
 fixes E F BP BQ::"int\<times>nat" and tP tQ::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and tP: "0<tP" and tQ: "0<tQ"
 and earlyP: "tP<of_nat l*of_int(rho+sigma)" and earlyQ: "tQ<of_nat l*of_int(rho+sigma)"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F"
 and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BP: "BP\<in>ramified_pbw_support l P" and BQ: "BQ\<in>ramified_pbw_support l Q"
 and Plower: "snd BP<snd E" and Qlower: "snd BQ<snd F"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
 and Ptie: "of_int(ramified_weight l rho sigma BP)-tP*of_nat(snd BP)=of_int VP-tP*of_nat(snd E)"
 and Qtie: "of_int(ramified_weight l rho sigma BQ)-tQ*of_nat(snd BQ)=of_int VQ-tQ*of_nat(snd F)"
 shows "tP=tQ"
 by (rule ramified_exact_pair_first_slopes_equal_of_one_early[OF l rho P Q exact tP tQ _
 Eorder Forder old EP FQ BP BQ Plower Qlower Eold Fold Pold Qold Pfirst Qfirst Ptie Qtie])
   (use earlyP in blast)

section \<open>Ramified One Sided First Slope\<close>

lemma ramified_exact_pair_first_slope_forces_mate_lower_order:
 fixes E F B::"int\<times>nat" and tP::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and positive: "0<tP" and early: "tP<of_nat l*of_int(rho+sigma)"
 and order: "2\<le>snd F" and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BP: "B\<in>ramified_pbw_support l P" and lower: "snd B<snd E"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Pfirst: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
 and Btie: "of_int(ramified_weight l rho sigma B)-tP*of_nat(snd B)=of_int VP-tP*of_nat(snd E)"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"

 shows "\<exists>b\<in>ramified_pbw_support l Q. snd b<snd F"
proof (rule ccontr)
 assume none: "\<not>(\<exists>b\<in>ramified_pbw_support l Q. snd b<snd F)"
 have allOrder: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>snd F\<le>snd q"
   using none by auto
 let ?tQ="tP+1"
 have before: "tP<?tQ" by simp
 have nonneg: "0\<le>?tQ" using positive by arith
 have Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-?tQ*of_nat(snd q)\<le>of_int VQ-?tQ*of_nat(snd F)"
 proof -
   fix q assume q: "q\<in>ramified_pbw_support l Q"
   have weight: "(of_int(ramified_weight l rho sigma q)::rat)\<le>of_int VQ" using Qold[OF q] by simp
   have order: "(of_nat(snd F)::rat)\<le>of_nat(snd q)" using allOrder[OF q] by simp
   have product: "?tQ*of_nat(snd F)\<le>?tQ*of_nat(snd q)" by (rule mult_left_mono[OF order nonneg])
   show "of_int(ramified_weight l rho sigma q)-?tQ*of_nat(snd q)\<le>of_int VQ-?tQ*of_nat(snd F)"
     using weight product by linarith
 qed
 show False by (rule ramified_exact_pair_no_earlier_first_slope[OF l rho P Q exact positive early
 before order old EP FQ BP lower Eold Fold Pfirst Btie Qold Qfirst])
qed

lemma ramified_exact_pair_mate_first_slope_forces_lower_order:
 fixes E F B::"int\<times>nat" and tQ::rat
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and positive: "0<tQ" and early: "tQ<of_nat l*of_int(rho+sigma)"
 and order: "2\<le>snd E" and old: "int(snd E)*fst F=int(snd F)*fst E"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and BQ: "B\<in>ramified_pbw_support l Q" and lower: "snd B<snd F"
 and Eold: "ramified_weight l rho sigma E=VP" and Fold: "ramified_weight l rho sigma F=VQ"
 and Qfirst: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
 and Btie: "of_int(ramified_weight l rho sigma B)-tQ*of_nat(snd B)=of_int VQ-tQ*of_nat(snd F)"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"

 shows "\<exists>b\<in>ramified_pbw_support l P. snd b<snd E"
proof (rule ccontr)
 assume none: "\<not>(\<exists>b\<in>ramified_pbw_support l P. snd b<snd E)"
 have allOrder: "\<And>q. q\<in>ramified_pbw_support l P \<Longrightarrow>snd E\<le>snd q"
   using none by auto
 let ?tP="tQ+1"
 have before: "tQ<?tP" by simp
 have nonneg: "0\<le>?tP" using positive by arith
 have Pfirst: "\<And>q. q\<in>ramified_pbw_support l P \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-?tP*of_nat(snd q)\<le>of_int VP-?tP*of_nat(snd E)"
 proof -
   fix q assume q: "q\<in>ramified_pbw_support l P"
   have weight: "(of_int(ramified_weight l rho sigma q)::rat)\<le>of_int VP" using Pold[OF q] by simp
   have order: "(of_nat(snd E)::rat)\<le>of_nat(snd q)" using allOrder[OF q] by simp
   have product: "?tP*of_nat(snd E)\<le>?tP*of_nat(snd q)" by (rule mult_left_mono[OF order nonneg])
   show "of_int(ramified_weight l rho sigma q)-?tP*of_nat(snd q)\<le>of_int VP-?tP*of_nat(snd E)"
     using weight product by linarith
 qed
 show False by (rule ramified_exact_pair_no_later_first_slope[OF l rho P Q exact positive early
 before order old EP FQ BQ lower Eold Fold Qfirst Btie Pold Pfirst])
qed

section \<open>Ramified Common Adjacent Direction\<close>

lemma ramified_exact_pair_exists_common_early_adjacent_face:
 fixes E F::"int\<times>nat"
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and EP: "E\<in>ramified_pbw_support l P" and FQ: "F\<in>ramified_pbw_support l Q"
 and Eweight: "ramified_weight l rho sigma E=VP" and Fweight: "ramified_weight l rho sigma F=VQ"
 and Egrade: "fst E-int l*int(snd E)<0" and Fgrade: "fst F-int l*int(snd F)<0"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F"
 and old: "int(snd E)*fst F=int(snd F)*fst E"
 and Ptop: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p\<le>VP"
 and Qtop: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q\<le>VQ"
 and Pstart: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>ramified_weight l rho sigma p=VP \<Longrightarrow>snd E\<le>snd p"
 and Qstart: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>ramified_weight l rho sigma q=VQ \<Longrightarrow>snd F\<le>snd q"
 shows "\<exists>t::rat. 0<t \<and>t<of_nat l*of_int(rho+sigma) \<and>
 (\<forall>p\<in>ramified_pbw_support l P. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd E)) \<and>
 (\<forall>q\<in>ramified_pbw_support l Q. of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int VQ-t*of_nat(snd F)) \<and>
 (\<exists>BP\<in>ramified_pbw_support l P. snd BP<snd E \<and>of_int(ramified_weight l rho sigma BP)-t*of_nat(snd BP)=of_int VP-t*of_nat(snd E)) \<and>
 (\<exists>BQ\<in>ramified_pbw_support l Q. snd BQ<snd F \<and>of_int(ramified_weight l rho sigma BQ)-t*of_nat(snd BQ)=of_int VQ-t*of_nat(snd F))"
proof -
 let ?earlyP = "\<exists>t::rat. 0<t \<and>t<of_nat l*of_int(rho+sigma) \<and>
   (\<forall>p\<in>ramified_pbw_support l P. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int VP-t*of_nat(snd E)) \<and>
   (\<exists>C\<in>ramified_pbw_support l P. snd C<snd E \<and>of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int VP-t*of_nat(snd E))"
 let ?earlyQ = "\<exists>t::rat. 0<t \<and>t<of_nat l*of_int(rho+sigma) \<and>
   (\<forall>q\<in>ramified_pbw_support l Q. of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int VQ-t*of_nat(snd F)) \<and>
   (\<exists>C\<in>ramified_pbw_support l Q. snd C<snd F \<and>of_int(ramified_weight l rho sigma C)-t*of_nat(snd C)=of_int VQ-t*of_nat(snd F))"
 have first: "?earlyP \<or> ?earlyQ"
   by (rule ramified_exact_pair_exists_early_adjacent_slope[where EP=E and EQ=F and VP=VP and VQ=VQ,
     OF l rho positive P Q exact Eweight Fweight Egrade Fgrade Ptop Qtop Pstart Qstart])
 from first show ?thesis
 proof (elim disjE)
   assume earlyPdata: "?earlyP"
   from earlyPdata obtain tP :: rat and BP :: "int\<times>nat" where tP: "0<tP" and earlyP: "tP<of_nat l*of_int(rho+sigma)"
   and Pfirst:
     "\<forall>p\<in>ramified_pbw_support l P. of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
   and BP: "BP\<in>ramified_pbw_support l P" and Plower: "snd BP<snd E"
   and Ptie: "of_int(ramified_weight l rho sigma BP)-tP*of_nat(snd BP)=of_int VP-tP*of_nat(snd E)"
     by blast
   have PfirstRule: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
   of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)" using Pfirst by blast
   have belowQ: "\<exists>b\<in>ramified_pbw_support l Q. snd b<snd F"
     by (rule ramified_exact_pair_first_slope_forces_mate_lower_order[OF l rho P Q exact tP earlyP
       Forder old EP FQ BP Plower Eweight Fweight PfirstRule Ptie Qtop])
   obtain tQ :: rat and BQ :: "int\<times>nat" where tQ: "0<tQ"
   and Qfirst:
     "\<forall>q\<in>ramified_pbw_support l Q. of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
   and BQ: "BQ\<in>ramified_pbw_support l Q" and Qlower: "snd BQ<snd F"
   and Qtie: "of_int(ramified_weight l rho sigma BQ)-tQ*of_nat(snd BQ)=of_int VQ-tQ*of_nat(snd F)"
     using finiteSupport_exists_adjacent_rational_slope[where S="ramified_pbw_support l Q"
 and w="ramified_weight l rho sigma" and V=VQ and M="snd F",
 OF ramified_pbw_support_finite Qtop Qstart belowQ] by blast
   have QfirstRule: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
   of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)" using Qfirst by blast
   have early: "tP<of_nat l*of_int(rho+sigma) \<or>tQ<of_nat l*of_int(rho+sigma)" using earlyP by blast
   have equal: "tP=tQ"
     by (rule ramified_exact_pair_first_slopes_equal_of_one_early[OF l rho P Q exact
      tP tQ early Eorder Forder old EP FQ BP BQ Plower Qlower Eweight Fweight Ptop Qtop PfirstRule QfirstRule Ptie Qtie])
   have QfirstP: "\<forall>q\<in>ramified_pbw_support l Q.
   of_int(ramified_weight l rho sigma q)-tP*of_nat(snd q)\<le>of_int VQ-tP*of_nat(snd F)"
     using Qfirst by (simp only: equal)
   have QtieP: "of_int(ramified_weight l rho sigma BQ)-tP*of_nat(snd BQ)=of_int VQ-tP*of_nat(snd F)"
     using Qtie by (simp only: equal)
   have Poccupied: "\<exists>b\<in>ramified_pbw_support l P. snd b<snd E \<and>
   of_int(ramified_weight l rho sigma b)-tP*of_nat(snd b)=of_int VP-tP*of_nat(snd E)"
   proof (rule bexI[where x=BP])
     show "snd BP<snd E \<and>
       of_int(ramified_weight l rho sigma BP)-tP*of_nat(snd BP)=of_int VP-tP*of_nat(snd E)"
       by (rule conjI[OF Plower Ptie])
     show "BP\<in>ramified_pbw_support l P" by (rule BP)
   qed
   have Qoccupied: "\<exists>b\<in>ramified_pbw_support l Q. snd b<snd F \<and>
   of_int(ramified_weight l rho sigma b)-tP*of_nat(snd b)=of_int VQ-tP*of_nat(snd F)"
   proof (rule bexI[where x=BQ])
     show "snd BQ<snd F \<and>
       of_int(ramified_weight l rho sigma BQ)-tP*of_nat(snd BQ)=of_int VQ-tP*of_nat(snd F)"
       by (rule conjI[OF Qlower QtieP])
     show "BQ\<in>ramified_pbw_support l Q" by (rule BQ)
   qed
   show ?thesis
     by (rule exI[where x=tP],
         rule conjI[OF tP conjI[OF earlyP conjI[OF Pfirst conjI[OF QfirstP conjI[OF Poccupied Qoccupied]]]]])
 next
   assume earlyQdata: "?earlyQ"
   from earlyQdata obtain tQ :: rat and BQ :: "int\<times>nat" where tQ: "0<tQ" and earlyQ: "tQ<of_nat l*of_int(rho+sigma)"
   and Qfirst:
     "\<forall>q\<in>ramified_pbw_support l Q. of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)"
   and BQ: "BQ\<in>ramified_pbw_support l Q" and Qlower: "snd BQ<snd F"
   and Qtie: "of_int(ramified_weight l rho sigma BQ)-tQ*of_nat(snd BQ)=of_int VQ-tQ*of_nat(snd F)"
     by blast
   have QfirstRule: "\<And>q. q\<in>ramified_pbw_support l Q \<Longrightarrow>
   of_int(ramified_weight l rho sigma q)-tQ*of_nat(snd q)\<le>of_int VQ-tQ*of_nat(snd F)" using Qfirst by blast
   have belowP: "\<exists>b\<in>ramified_pbw_support l P. snd b<snd E"
     by (rule ramified_exact_pair_mate_first_slope_forces_lower_order[OF l rho P Q exact tQ earlyQ
       Eorder old EP FQ BQ Qlower Eweight Fweight QfirstRule Qtie Ptop])
   obtain tP :: rat and BP :: "int\<times>nat" where tP: "0<tP"
   and Pfirst:
     "\<forall>p\<in>ramified_pbw_support l P. of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)"
   and BP: "BP\<in>ramified_pbw_support l P" and Plower: "snd BP<snd E"
   and Ptie: "of_int(ramified_weight l rho sigma BP)-tP*of_nat(snd BP)=of_int VP-tP*of_nat(snd E)"
     using finiteSupport_exists_adjacent_rational_slope[where S="ramified_pbw_support l P"
 and w="ramified_weight l rho sigma" and V=VP and M="snd E",
 OF ramified_pbw_support_finite Ptop Pstart belowP] by blast
   have PfirstRule: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
   of_int(ramified_weight l rho sigma p)-tP*of_nat(snd p)\<le>of_int VP-tP*of_nat(snd E)" using Pfirst by blast
   have early: "tP<of_nat l*of_int(rho+sigma) \<or>tQ<of_nat l*of_int(rho+sigma)" using earlyQ by blast
   have equal: "tP=tQ"
     by (rule ramified_exact_pair_first_slopes_equal_of_one_early[OF l rho P Q exact
      tP tQ early Eorder Forder old EP FQ BP BQ Plower Qlower Eweight Fweight Ptop Qtop PfirstRule QfirstRule Ptie Qtie])
   have PfirstQ: "\<forall>p\<in>ramified_pbw_support l P.
   of_int(ramified_weight l rho sigma p)-tQ*of_nat(snd p)\<le>of_int VP-tQ*of_nat(snd E)"
     using Pfirst by (simp only: equal)
   have PtieQ: "of_int(ramified_weight l rho sigma BP)-tQ*of_nat(snd BP)=of_int VP-tQ*of_nat(snd E)"
     using Ptie by (simp only: equal)
   have Poccupied: "\<exists>b\<in>ramified_pbw_support l P. snd b<snd E \<and>
   of_int(ramified_weight l rho sigma b)-tQ*of_nat(snd b)=of_int VP-tQ*of_nat(snd E)"
   proof (rule bexI[where x=BP])
     show "snd BP<snd E \<and>
       of_int(ramified_weight l rho sigma BP)-tQ*of_nat(snd BP)=of_int VP-tQ*of_nat(snd E)"
       by (rule conjI[OF Plower PtieQ])
     show "BP\<in>ramified_pbw_support l P" by (rule BP)
   qed
   have Qoccupied: "\<exists>b\<in>ramified_pbw_support l Q. snd b<snd F \<and>
   of_int(ramified_weight l rho sigma b)-tQ*of_nat(snd b)=of_int VQ-tQ*of_nat(snd F)"
   proof (rule bexI[where x=BQ])
     show "snd BQ<snd F \<and>
       of_int(ramified_weight l rho sigma BQ)-tQ*of_nat(snd BQ)=of_int VQ-tQ*of_nat(snd F)"
       by (rule conjI[OF Qlower Qtie])
     show "BQ\<in>ramified_pbw_support l Q" by (rule BQ)
   qed
   show ?thesis
     by (rule exI[where x=tQ],
         rule conjI[OF tQ conjI[OF earlyQ conjI[OF PfirstQ conjI[OF Qfirst conjI[OF Poccupied Qoccupied]]]]])
 qed
qed

end
