theory Finite_Cut_Transport
  imports Polynomial_Ramified_Lift Weight_Filtration_Joseph Ramified_Companion_Budget
    Bivariate_Multiplicity_Ratios
begin

text \<open>Finite cut map chains, injection and linear transport, word growth, ramified lower
support, weight components, homogeneous realization, and restricted weight
filtrations.\<close>

section \<open>Finite Cut Map Chain\<close>

lemma finite_cut_aut_diff:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and U: "U\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts (T-U)=ramified_finite_cut_aut l cuts T-ramified_finite_cut_aut l cuts U"
proof (induction cuts)
  case Nil show ?case by simp
next
  case (Cons a cuts)
  have hom: "ramified_alg_hom_on l (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a))"
    using ramified_cut_aut_certificate[OF l, of "cut_rho a" "cut_sigma a" "cut_root a"]
    unfolding ramified_alg_aut_on_def by blast
  have Tc: "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  have Uc: "ramified_finite_cut_aut l cuts U\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l U])
  show ?case by (simp only: ramified_finite_cut_aut.simps Cons.IH ramified_hom_diff[OF hom Tc Uc])
qed

lemma finite_cut_aut_comp:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and U: "U\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts (laurent_comp T U)=
    laurent_comp (ramified_finite_cut_aut l cuts T) (ramified_finite_cut_aut l cuts U)"
proof (induction cuts)
  case Nil show ?case by simp
next
  case (Cons a cuts)
  have hom: "ramified_alg_hom_on l (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a))"
    using ramified_cut_aut_certificate[OF l, of "cut_rho a" "cut_sigma a" "cut_root a"]
    unfolding ramified_alg_aut_on_def by blast
  have Tc: "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  have Uc: "ramified_finite_cut_aut l cuts U\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l U])
  show ?case by (simp only: ramified_finite_cut_aut.simps Cons.IH ramified_hom_comp[OF hom Tc Uc])
qed

lemma finite_cut_aut_zero:
  assumes l: "0<l"
  shows "ramified_finite_cut_aut l cuts (0::laurent_operator)=0"
proof -
  have z: "(0::laurent_operator)\<in>ramified_operator_algebra l"
    unfolding ramified_operator_algebra_def by (rule laurent_adjoin_zero)
  have same: "ramified_finite_cut_aut l cuts (0-0)=
    ramified_finite_cut_aut l cuts 0-ramified_finite_cut_aut l cuts 0"
    by (rule finite_cut_aut_diff[OF l z z])
  show ?thesis using same by (simp only: diff_self)
qed

lemma finite_cut_image_zero:
  assumes l: "0<l"
  shows "finite_cut_image l cuts (0::complex poly_operator)=0"
  by (simp only: finite_cut_image_def polynomial_ramified_lift_zero finite_cut_aut_zero[OF l])

lemma finite_cut_image_commutator:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and R: "R\<in>weyl_algebra"
  shows "finite_cut_image l cuts (op_comp P R-op_comp R P)=
    laurent_comp (finite_cut_image l cuts P) (finite_cut_image l cuts R)-
    laurent_comp (finite_cut_image l cuts R) (finite_cut_image l cuts P)"
proof -
  have Pc: "polynomial_ramified_lift l P\<in>ramified_operator_algebra l"
    and Rc: "polynomial_ramified_lift l R\<in>ramified_operator_algebra l"
    by (rule polynomial_ramified_lift_carrier)+
  have PR:
    "laurent_comp (polynomial_ramified_lift l P) (polynomial_ramified_lift l R)\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_comp[OF Pc Rc])
  have RP:
    "laurent_comp (polynomial_ramified_lift l R) (polynomial_ramified_lift l P)\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_comp[OF Rc Pc])
  show ?thesis by (simp only: finite_cut_image_def polynomial_ramified_lift_commutator[OF l R P]
    finite_cut_aut_diff[OF l PR RP] finite_cut_aut_comp[OF l Pc Rc] finite_cut_aut_comp[OF l Rc Pc])
qed

primrec ramifiedJosephChain :: "laurent_operator \<Rightarrow> laurent_operator \<Rightarrow> nat \<Rightarrow> laurent_operator" where
  "ramifiedJosephChain U V 0=V"
| "ramifiedJosephChain U V (Suc n)=laurent_comp U (ramifiedJosephChain U V n)-laurent_comp (ramifiedJosephChain U V n) U"

lemma finite_cut_image_joseph_chain:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and R: "R\<in>weyl_algebra"
  shows "finite_cut_image l cuts (josephCommutatorChain P R n)=
    ramifiedJosephChain (finite_cut_image l cuts P) (finite_cut_image l cuts R) n"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have carrier: "josephCommutatorChain P R n\<in>weyl_algebra"
    by (rule josephCommutatorChain_weyl[OF P R])
  show ?case by (simp only: josephCommutatorChain.simps finite_cut_image_commutator[OF l P carrier]
    Suc.IH ramifiedJosephChain.simps)
qed

lemma ramified_generated_chain_terminates_of_finite_cut_map:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and R: "R\<in>op_adjoin {P,Q}"
  shows "\<exists>n. ramifiedJosephChain (finite_cut_image l cuts P) (finite_cut_image l cuts R) n=0"
proof -
  have Rc: "R\<in>weyl_algebra" using weyl_nested_adjoin[of "{P,Q}"] P Q R by blast
  obtain n where killed: "josephCommutatorChain P R n=0"
    using joseph_chain_terminates_on_adjoin[OF P Q exact R] by blast
  have mapped: "ramifiedJosephChain (finite_cut_image l cuts P) (finite_cut_image l cuts R) n=0"
    using finite_cut_image_joseph_chain[OF l P Rc, where cuts=cuts and n=n]
    by (simp only: killed finite_cut_image_zero[OF l])
  show ?thesis
  proof (rule exI[of _ n])
    show "ramifiedJosephChain (finite_cut_image l cuts P) (finite_cut_image l cuts R) n=0"
      by (rule mapped)
  qed
qed

section \<open>Ramified Cut Lower Support\<close>

definition laurent_lower :: "ramified_laurent \<Rightarrow> int \<Rightarrow> bool" where
  "laurent_lower f A \<longleftrightarrow> (\<forall>i\<in>Poly_Mapping.keys f. A\<le>i)"

lemma laurent_lower_zero: "laurent_lower 0 A"
  by (simp add: laurent_lower_def)

lemma laurent_lower_one: "laurent_lower 1 0"
  by (simp add: laurent_lower_def Poly_Mapping.in_keys_iff Poly_Mapping.lookup_one when_def)

lemma laurent_lower_mono:
  "B\<le>A \<Longrightarrow> laurent_lower f A \<Longrightarrow> laurent_lower f B"
  unfolding laurent_lower_def by force

lemma laurent_lower_add:
  "laurent_lower f A \<Longrightarrow> laurent_lower g A \<Longrightarrow> laurent_lower (f+g) A"
  using Poly_Mapping.keys_add[of f g] unfolding laurent_lower_def by blast

lemma laurent_lower_mul:
  "laurent_lower f A \<Longrightarrow> laurent_lower g B \<Longrightarrow> laurent_lower (f*g) (A+B)"
  using Poly_Mapping.keys_mult[of f g] unfolding laurent_lower_def by force

lemma laurent_lower_derivative:
  "laurent_lower f A \<Longrightarrow> laurent_lower (ramified_derivative l f) (A-int l)"
  using ramified_derivative_support[of l f] unfolding laurent_lower_def by force

lemma ramified_shift_pbw_power_lower:
  assumes shift: "laurent_lower h (-int l)"
  shows "laurent_lower (Poly_Mapping.lookup (ramified_shift_pbw_power l h n) j) (-int l*int n)"
proof (induction n arbitrary: j)
  case 0
  show ?case
  proof (cases "j=0")
    case True then show ?thesis
      by (simp add: ramified_shift_pbw_power.simps Poly_Mapping.lookup_single when_def
          laurent_lower_one)
  next
    case False then show ?thesis
      by (simp add: ramified_shift_pbw_power.simps Poly_Mapping.lookup_single
          Poly_Mapping.lookup_one when_def laurent_lower_zero)
  qed
next
  case (Suc n)
  let ?a = "ramified_shift_pbw_power l h n"
  let ?A = "-int l*int (Suc n)"
  have lower_step: "?A\<le>-int l*int n" by (simp add: algebra_simps)
  have prev: "laurent_lower (if j=0 then 0 else Poly_Mapping.lookup ?a (j-1)) ?A"
  proof (cases "j=0")
    case True then show ?thesis by (simp add: laurent_lower_zero)
  next
    case False
    show ?thesis by (simp only: False if_False; rule laurent_lower_mono[OF lower_step Suc.IH])
  qed
  have derivative_bound: "-int l*int n-int l=?A" by (simp add: algebra_simps; arith)
  have derivative: "laurent_lower (ramified_derivative l (Poly_Mapping.lookup ?a j)) ?A"
    using laurent_lower_derivative[OF Suc.IH[of j], where l=l]
    by (simp only: derivative_bound)
  have product_bound: "-int l+(-int l*int n)=?A" by (simp add: algebra_simps; arith)
  have product: "laurent_lower (h*Poly_Mapping.lookup ?a j) ?A"
    using laurent_lower_mul[OF shift Suc.IH[of j]] by (simp only: product_bound)
  show ?case by (simp only: ramified_shift_pbw_power.simps ramified_shift_pbw_step_apply)
    (rule laurent_lower_add[OF laurent_lower_add[OF prev derivative] product])
qed

lemma ramified_cut_exponent_nonpos:
  assumes rho: "0<rho" and divides: "rho dvd int l" and sigma: "sigma\<le>0"
  shows "ramified_cut_exponent l rho sigma\<le>0"
proof -
  have weight: "rho*ramified_cut_exponent l rho sigma=int l*sigma"
    by (rule ramified_cut_exponent_weight[OF divides])
  have nonpos: "int l*sigma\<le>0" using sigma by (intro mult_nonneg_nonpos) simp_all
  have product: "rho*ramified_cut_exponent l rho sigma\<le>rho*0" using weight nonpos by simp
  show ?thesis using product by (simp only: mult_le_cancel_left_pos[OF rho])
qed

lemma ramified_cut_shift_lower:
  assumes bound: "-int l\<le>ramified_cut_exponent l rho sigma"
  shows "laurent_lower (ramified_cut_shift l rho sigma c) (-int l)"
proof -
  have keys:
    "Poly_Mapping.keys (ramified_cut_shift l rho sigma c)\<subseteq>{ramified_cut_exponent l rho sigma}"
    by (simp add: ramified_cut_shift_def)
  show ?thesis using keys bound unfolding laurent_lower_def by blast
qed

lemma ramified_cut_power_lower:
  assumes l: "0<l" and rho: "0<rho" and divides: "rho dvd int l" and positive: "0<rho+sigma"
  shows "laurent_lower (Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)
    (-int l*int n)"
proof (rule ramified_shift_pbw_power_lower)
  have "-int l<ramified_cut_exponent l rho sigma"
    by (rule ramified_cut_exponent_gt_neg_index[OF l rho divides positive])
  then show "laurent_lower (ramified_cut_shift l rho sigma c) (-int l)"
    by (intro ramified_cut_shift_lower) simp
qed

lemma ramified_cut_aut_support_box:
  assumes l: "0<l" and rho: "0<rho" and divides: "rho dvd int l"
    and sigma: "sigma\<le>0" and positive: "0<rho+sigma"
    and T: "T\<in>ramified_operator_algebra l"
    and order: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<Longrightarrow> n\<le>J"
    and box: "\<And>n i. i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n) \<Longrightarrow>
      A\<le>i \<and> i\<le>B"
    and support: "(i,j)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T)"
  shows "A-int l*int J\<le>i \<and> i\<le>B \<and> j\<le>J"
proof -
  have cutcarrier: "ramified_cut_aut l rho sigma c T\<in>ramified_operator_algebra l"
    by (rule ramified_cut_aut_mem[OF l T])
  have coeffnz: "ramified_pbw_coeff l (ramified_cut_aut l rho sigma c T) i j\<noteq>0"
    using ramified_pbw_support_mem_iff[OF l cutcarrier] support by blast
  have sumnz: "(\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
      Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j) i)\<noteq>0"
    using coeffnz by (simp only: ramified_cut_aut_pbw_coeff_finset[OF l T]; simp)
  obtain n where n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    and summand: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
      Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j) i\<noteq>0"
    using sumnz by (rule sum.not_neutral_contains_not_neutral)
  have nJ: "n\<le>J" by (rule order[OF n])
  have jn: "j\<le>n"
  proof (rule ccontr)
    assume "\<not>j\<le>n" then have above: "n<j" by arith
    have zero:
      "Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j=0"
      by (rule ramified_shift_pbw_power_zero_above[OF above])
    show False using summand by (simp only: zero mult_zero_right Poly_Mapping.lookup_zero; simp)
  qed
  have lower: "laurent_lower (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n) A"
    using box unfolding laurent_lower_def by blast
  have upper: "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n) B"
    using box unfolding laurent_upper_def by blast
  have productkey: "i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
      Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)"
    using summand by (simp only: Poly_Mapping.in_keys_iff; simp)
  have lo: "A+(-int l*int n)\<le>i"
    using laurent_lower_mul[OF lower ramified_cut_power_lower[where c=c and n=n and j=j, OF l rho divides positive]] productkey
      unfolding laurent_lower_def by blast
  have hi: "i\<le>B+(int n-int j)*ramified_cut_exponent l rho sigma"
    using laurent_upper_mul[OF upper ramified_cut_power_upper[where c=c and n=n and j=j, OF l rho divides positive]] productkey
      unfolding laurent_upper_def by blast
  have knonpos: "ramified_cut_exponent l rho sigma\<le>0"
    by (rule ramified_cut_exponent_nonpos[OF rho divides sigma])
  have productnonpos: "(int n-int j)*ramified_cut_exponent l rho sigma\<le>0"
    by (rule mult_nonneg_nonpos) (use jn knonpos in auto)
  have cast: "int n\<le>int J" using nJ by simp
  have mul: "int l*int n\<le>int l*int J" by (rule mult_left_mono[OF cast]) simp
  show ?thesis using lo hi mul productnonpos jn nJ by arith
qed

section \<open>Finite Cut Image Injection\<close>

lemma ramified_cut_aut_injective_on_carrier:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and U: "U\<in>ramified_operator_algebra l"
    and equal: "ramified_cut_aut l rho sigma c T=ramified_cut_aut l rho sigma c U"
  shows "T=U"
proof -
  let ?G = "ramified_shear_hom l (-ramified_cut_shift l rho sigma c)"
  have certificate: "ramified_alg_aut_on l (ramified_cut_aut l rho sigma c) ?G"
    by (rule ramified_cut_aut_certificate[OF l])
  have left: "?G (ramified_cut_aut l rho sigma c T)=T"
    and right: "?G (ramified_cut_aut l rho sigma c U)=U"
    using certificate T U unfolding ramified_alg_aut_on_def by blast+
  have image: "?G (ramified_cut_aut l rho sigma c T)=?G (ramified_cut_aut l rho sigma c U)"
    by (rule arg_cong[OF equal])
  show ?thesis using image by (simp only: left right)
qed

lemma finite_cut_aut_injective_on_carrier:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and U: "U\<in>ramified_operator_algebra l"
    and equal: "ramified_finite_cut_aut l cuts T=ramified_finite_cut_aut l cuts U"
  shows "T=U"
  using equal
proof (induction cuts)
  case Nil
  show ?case using Nil.prems by (simp only: ramified_finite_cut_aut.simps)
next
  case (Cons a cuts)
  have Tc: "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  have Uc: "ramified_finite_cut_aut l cuts U\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l U])
  have equal_step: "ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a)
       (ramified_finite_cut_aut l cuts T)=
    ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a)
       (ramified_finite_cut_aut l cuts U)"
    using Cons.prems by (simp only: ramified_finite_cut_aut.simps)
  have equal_tail: "ramified_finite_cut_aut l cuts T=ramified_finite_cut_aut l cuts U"
    by (rule ramified_cut_aut_injective_on_carrier[OF l Tc Uc equal_step])
  show ?case by (rule Cons.IH[OF equal_tail])
qed

lemma finite_cut_image_injective:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and Q: "Q\<in>weyl_algebra"
    and equal: "finite_cut_image l cuts P=finite_cut_image l cuts Q"
  shows "P=Q"
proof -
  have lifted: "polynomial_ramified_lift l P=polynomial_ramified_lift l Q"
    by (rule finite_cut_aut_injective_on_carrier[OF l polynomial_ramified_lift_carrier
      polynomial_ramified_lift_carrier]) (use equal in \<open>simp only: finite_cut_image_def\<close>)
  show ?thesis by (rule polynomial_ramified_lift_injective[OF l P Q lifted])
qed

lemma finite_cut_image_nonzero_iff:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "finite_cut_image l cuts P\<noteq>0 \<longleftrightarrow> P\<noteq>0"
proof -
  have z: "(0::complex poly_operator)\<in>weyl_algebra"
    unfolding weyl_algebra_def by (rule op_adjoin_zero)
  have forward: "finite_cut_image l cuts P=0 \<Longrightarrow> P=0"
  proof -
    assume image: "finite_cut_image l cuts P=0"
    have equal: "finite_cut_image l cuts P=finite_cut_image l cuts 0"
      by (simp only: image finite_cut_image_zero[OF l])
    show "P=0" by (rule finite_cut_image_injective[OF l P z equal])
  qed
  have backward: "P=0 \<Longrightarrow> finite_cut_image l cuts P=0"
    by (simp only: finite_cut_image_zero[OF l])
  show ?thesis using forward backward by blast
qed

section \<open>Ramified Finite Cut Support\<close>

lemma ramified_finite_cut_aut_support_box:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and order: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<Longrightarrow> n\<le>J"
    and box: "\<And>n i. i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n) \<Longrightarrow>
      A\<le>i \<and> i\<le>B"
    and history: "admissible_ramified_history l cuts"
    and support: "(i,j)\<in>ramified_pbw_support l (ramified_finite_cut_aut l cuts T)"
  shows "A-int(length cuts)*int l*int J\<le>i \<and> i\<le>B \<and> j\<le>J"
  using history support
proof (induction cuts arbitrary: i j)
  case Nil
  have supported: "(i,j)\<in>ramified_pbw_support l T"
    using Nil.prems(2) by (simp only: ramified_finite_cut_aut.simps)
  have coeffnz: "ramified_pbw_coeff l T i j\<noteq>0"
    using ramified_pbw_support_mem_iff[OF l T] supported by blast
  have inner: "i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)"
    using coeffnz by (simp only: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff; simp)
  have outer: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    using inner by (auto simp: Poly_Mapping.in_keys_iff)
  show ?case using box[OF inner] order[OF outer] by simp
next
  case (Cons a cuts)
  let ?U = "ramified_finite_cut_aut l cuts T"
  have history_tail: "admissible_ramified_history l cuts" and admissible:
    "admissible_ramified_cut l a"
    using Cons.prems(1) by (auto simp: admissible_ramified_history_def)
  have rho: "0<cut_rho a" and divides: "cut_rho a dvd int l"
    and sigma: "cut_sigma a\<le>0" and positive: "0<cut_rho a+cut_sigma a"
    using admissible by (auto simp: admissible_ramified_cut_def)
  have U: "?U\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  have support_tail: "A-int(length cuts)*int l*int J\<le>u \<and> u\<le>B \<and> n\<le>J"
    if "(u,n)\<in>ramified_pbw_support l ?U" for u n
    by (rule Cons.IH[OF history_tail that])
  have Uorder: "n\<le>J" if n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l ?U)" for n
  proof -
    have top: "(ramified_pbw_top_laurent l ?U n,n)\<in>ramified_pbw_support l ?U"
      by (rule ramified_pbw_top_laurent_support[OF n])
    show ?thesis using support_tail[OF top] by blast
  qed
  have Ubox: "A-int(length cuts)*int l*int J\<le>u \<and> u\<le>B"
    if key: "u\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l ?U) n)" for n u
  proof -
    have coeffnz: "ramified_pbw_coeff l ?U u n\<noteq>0"
      using key by (simp only: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff; simp)
    have supported: "(u,n)\<in>ramified_pbw_support l ?U"
      using coeffnz ramified_pbw_support_mem_iff[OF l U] by blast
    show ?thesis using support_tail[OF supported] by blast
  qed
  have cut_support:
    "(i,j)\<in>ramified_pbw_support l (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) ?U)"
    using Cons.prems(2) by (simp only: ramified_finite_cut_aut.simps)
  have bound: "(A-int(length cuts)*int l*int J)-int l*int J\<le>i \<and> i\<le>B \<and> j\<le>J"
    by (rule ramified_cut_aut_support_box[OF l rho divides sigma positive U Uorder Ubox cut_support])
  show ?case using bound by (simp add: algebra_simps)
qed

lemma ramified_finite_cut_aut_signed_weight_bound:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and order: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<Longrightarrow> n\<le>J"
    and box: "\<And>n i. i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n) \<Longrightarrow>
      0\<le>i \<and> i\<le>int l*int J"
    and history: "admissible_ramified_history l cuts"
    and support: "(i,j)\<in>ramified_pbw_support l (ramified_finite_cut_aut l cuts T)"
  shows "abs (ramified_weight l rho sigma (i,j))\<le>
    int l*((int(length cuts)+1)*abs rho+abs sigma)*int J"
proof -
  have bounds: "0-int(length cuts)*int l*int J\<le>i \<and> i\<le>int l*int J \<and> j\<le>J"
    by (rule ramified_finite_cut_aut_support_box[OF l T order box history support])
  have base_nonneg: "0\<le>int l*int J" by (intro mult_nonneg_nonneg) simp_all
  have growth_nonneg: "0\<le>int(length cuts)*int l*int J" by (intro mult_nonneg_nonneg) simp_all
  have index_bound: "abs i\<le>(int(length cuts)+1)*int l*int J"
  proof (rule abs_leI)
    show "i\<le>(int(length cuts)+1)*int l*int J" using bounds base_nonneg growth_nonneg
      by (simp only: distrib_right mult_1_left; arith)
    show "-i\<le>(int(length cuts)+1)*int l*int J" using bounds base_nonneg growth_nonneg
      by (simp only: distrib_right mult_1_left; arith)
  qed
  have order_bound: "abs (int j)\<le>int J" using bounds by simp
  have first: "abs rho*abs i\<le>abs rho*((int(length cuts)+1)*int l*int J)"
    by (rule mult_left_mono[OF index_bound]) simp
  have second: "int l*abs sigma*abs(int j)\<le>int l*abs sigma*int J"
    by (rule mult_left_mono[OF order_bound]) simp
  have triangle: "abs(ramified_weight l rho sigma (i,j))\<le>abs rho*abs i+int l*abs sigma*abs(int j)"
    unfolding ramified_weight_def
      by (simp only: fst_conv snd_conv; rule order_trans[OF abs_triangle_ineq])
      (simp add: abs_mult)
  show ?thesis using triangle first second by (simp add: algebra_simps; arith)
qed

section \<open>Finite Cut Linear Transport\<close>

interpretation ramified_operator_vector: vector_space normal_smult
  by standard (simp_all add: normal_smult_add_scalar normal_smult_add normal_smult_assoc)

lemma finite_cut_aut_add:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and U: "U\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts (T+U)=ramified_finite_cut_aut l cuts T+ramified_finite_cut_aut l cuts U"
proof (induction cuts)
  case Nil show ?case by simp
next
  case (Cons a cuts)
  have Tc: "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  have Uc: "ramified_finite_cut_aut l cuts U\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l U])
  show ?case by (simp only: ramified_finite_cut_aut.simps Cons.IH ramified_cut_aut_def
    ramified_shear_hom_def ramified_shear_candidate_add[OF l Tc Uc])
qed

lemma finite_cut_aut_smult:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts (normal_smult c T)=normal_smult c (ramified_finite_cut_aut l cuts T)"
proof (induction cuts)
  case Nil show ?case by simp
next
  case (Cons a cuts)
  have Tc: "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l T])
  show ?case by (simp only: ramified_finite_cut_aut.simps Cons.IH ramified_cut_aut_def
    ramified_shear_hom_def ramified_shear_candidate_smult[OF l Tc])
qed

lemma finite_cut_aut_sum:
  assumes l: "0<l" and finite: "finite S"
    and carrier: "\<And>d. d\<in>S \<Longrightarrow> T d\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts (\<Sum>d\<in>S. T d)=(\<Sum>d\<in>S. ramified_finite_cut_aut l cuts (T d))"
  using finite carrier
proof (induction S rule: finite_induct)
  case empty
  show ?case by (simp only: sum.empty finite_cut_aut_zero[OF l])
next
  case (insert d S)
  have d: "T d\<in>ramified_operator_algebra l" using insert.prems by simp
  have all: "\<And>e. e\<in>S \<Longrightarrow> T e\<in>ramified_operator_algebra l" using insert.prems by simp
  have total: "(\<Sum>e\<in>S. T e)\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_sum[OF insert.hyps(1) all])
  have ih: "ramified_finite_cut_aut l cuts (\<Sum>e\<in>S. T e)=(\<Sum>e\<in>S. ramified_finite_cut_aut l cuts (T e))"
    by (rule insert.IH[OF all])
  show ?case by (simp only: sum.insert[OF insert.hyps] finite_cut_aut_add[OF l d total] ih)
qed

lemma finite_cut_image_smult:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "finite_cut_image l cuts (\<lambda>p. smult c (P p))=normal_smult c (finite_cut_image l cuts P)"
  by (simp only: finite_cut_image_def polynomial_ramified_lift_smult[OF l P]
    finite_cut_aut_smult[OF l polynomial_ramified_lift_carrier])

lemma finite_cut_image_sum:
  assumes l: "0<l" and finite: "finite S"
    and carrier: "\<And>d. d\<in>S \<Longrightarrow> T d\<in>(weyl_algebra::complex poly_operator set)"
  shows "finite_cut_image l cuts (\<Sum>d\<in>S. T d)=(\<Sum>d\<in>S. finite_cut_image l cuts (T d))"
  by (simp only: finite_cut_image_def polynomial_ramified_lift_sum[OF l finite carrier]
    finite_cut_aut_sum[OF l finite polynomial_ramified_lift_carrier])

section \<open>Finite Cut Word Growth\<close>

definition rectangular_finite_cut_words where
  "rectangular_finite_cut_words l cuts P Q N M=
    (\<lambda>d. finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))) ` ({..<N}\<times>{..<M})"

lemma exact_pair_finite_cut_word_coefficients_zero:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and finite: "finite S"
    and relation:
      "(\<Sum>d\<in>S. normal_smult (c d) (finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))))=0"
    and member: "d\<in>S"
  shows "c d=0"
proof -
  let ?T = "\<lambda>d. \<lambda>r. smult (c d) (op_comp (P^^fst d) (Q^^snd d) r)"
  have words: "op_comp (P^^fst d) (Q^^snd d)\<in>weyl_algebra" for d
    by (rule exact_word_carrier[OF P Q])
  have carriers: "?T d\<in>weyl_algebra" for d by (rule weyl_scalar_closed[OF words])
  have sumcarrier: "(\<Sum>d\<in>S. ?T d)\<in>weyl_algebra"
    by (rule weyl_sum_closed) (rule carriers)
  have imagezero: "finite_cut_image l cuts (\<Sum>d\<in>S. ?T d)=0"
    by (simp only: finite_cut_image_sum[OF l finite carriers] finite_cut_image_smult[OF l words]
        relation)
  have zero: "(\<Sum>d\<in>S. ?T d)=0"
    using finite_cut_image_nonzero_iff[OF l sumcarrier, where cuts=cuts] imagezero by blast
  show ?thesis
    by (rule exact_pair_words_linearIndependent[OF weyl_linear[OF P] weyl_linear[OF Q] exact finite zero member])
qed

lemma exact_pair_finite_cut_word_index_injective:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "inj (\<lambda>d::nat\<times>nat. finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d)))"
proof (rule injI)
  fix d e :: "nat\<times>nat"
  assume equal: "finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))=
    finite_cut_image l cuts (op_comp (P^^fst e) (Q^^snd e))"
  have words: "op_comp (P^^fst k) (Q^^snd k)\<in>weyl_algebra" for k
    by (rule exact_word_carrier[OF P Q])
  have opeq: "op_comp (P^^fst d) (Q^^snd d)=op_comp (P^^fst e) (Q^^snd e)"
    by (rule finite_cut_image_injective[OF l words words equal])
  have symbols:
    "pbw_symbol (op_comp (P^^fst d) (Q^^snd d))=pbw_symbol (op_comp (P^^fst e) (Q^^snd e))"
    by (rule arg_cong[OF opeq])
  show "d=e" by (rule injD[OF exact_pair_word_symbol_index_injective[OF P Q exact] symbols])
qed

lemma exact_pair_rectangular_finite_cut_words_linearIndependent:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "ramified_operator_vector.independent (rectangular_finite_cut_words l cuts P Q N M)"
proof -
  let ?I = "{..<N}\<times>{..<M}"
  let ?v = "\<lambda>d. finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))"
  have injective: "inj_on ?v ?I"
    by (rule inj_on_subset[OF exact_pair_finite_cut_word_index_injective[OF l P Q exact]]) simp
  show ?thesis
  proof (rule ramified_operator_vector.independent_if_scalars_zero)
    show "finite (rectangular_finite_cut_words l cuts P Q N M)"
      by (simp add: rectangular_finite_cut_words_def)
    fix c x
    assume relation: "(\<Sum>x\<in>rectangular_finite_cut_words l cuts P Q N M. normal_smult (c x) x)=0"
      and member: "x\<in>rectangular_finite_cut_words l cuts P Q N M"
    have member_image: "x\<in>?v ` ?I" using member by (simp only: rectangular_finite_cut_words_def)
    obtain d where x: "x=?v d" and d: "d\<in>?I"
      by (rule imageE[OF member_image])
    have reindexed: "(\<Sum>d\<in>?I. normal_smult (c (?v d)) (?v d))=0"
      using relation
        by (simp only: rectangular_finite_cut_words_def sum.reindex[OF injective] comp_def)
    have "c (?v d)=0"
      by (rule exact_pair_finite_cut_word_coefficients_zero[OF l P Q exact _ reindexed d]) simp
    then show "c x=0" by (simp only: x)
  qed
qed

lemma exact_pair_rectangular_finite_cut_words_finrank:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "ramified_operator_vector.dim (ramified_operator_vector.span (rectangular_finite_cut_words l cuts P Q N M))=N*M"
proof -
  have independent:
    "ramified_operator_vector.independent (rectangular_finite_cut_words l cuts P Q N M)"
    by (rule exact_pair_rectangular_finite_cut_words_linearIndependent[OF l P Q exact])
  have injective:
    "inj_on (\<lambda>d::nat\<times>nat. finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))) ({..<N}\<times>{..<M})"
    by (rule inj_on_subset[OF exact_pair_finite_cut_word_index_injective[OF l P Q exact]]) simp
  show ?thesis by (simp only: ramified_operator_vector.dim_span_eq_card_independent[OF independent])
    (simp add: rectangular_finite_cut_words_def card_image[OF injective])
qed

section \<open>Ramified Weight Component\<close>

text \<open>Fixed weight components retain actual PBW coefficients at the unique
Laurent index of each derivative order. They do not require rho to divide l.\<close>

definition ramified_weight_component_polynomial ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> laurent_operator \<Rightarrow> complex poly" where
  "ramified_weight_component_polynomial l rho sigma b T=
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      monom (if rho dvd b-int l*sigma*int j
        then ramified_pbw_coeff l T ((b-int l*sigma*int j) div rho) j else 0) j)"

lemma ramified_weight_component_coeff:
  "coeff (ramified_weight_component_polynomial l rho sigma b T) j=
    (if rho dvd b-int l*sigma*int j
      then ramified_pbw_coeff l T ((b-int l*sigma*int j) div rho) j else 0)"
  by (cases "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)")
    (simp_all add: ramified_weight_component_polynomial_def coeff_sum ramified_pbw_coeff_def
        Poly_Mapping.in_keys_iff)

lemma ramified_weight_component_add:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and U: "U\<in>ramified_operator_algebra l"
  shows "ramified_weight_component_polynomial l rho sigma b (T+U)=
    ramified_weight_component_polynomial l rho sigma b T+ramified_weight_component_polynomial l rho sigma b U"
  by (rule poly_eqI) (simp add: ramified_weight_component_coeff ramified_pbw_coeff_def
    ramified_pbw_coeffs_add[OF l T U] Poly_Mapping.lookup_add split: if_splits)

lemma ramified_weight_component_smult:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
  shows "ramified_weight_component_polynomial l rho sigma b (normal_smult c T)=
    smult c (ramified_weight_component_polynomial l rho sigma b T)"
  by (rule poly_eqI) (simp add: ramified_weight_component_coeff ramified_pbw_coeff_def
    ramified_pbw_coeffs_smult[OF l T] split: if_splits)

lemma ramified_weight_component_coeff_on_grade:
  assumes rho: "rho\<noteq>0" and grade: "ramified_weight l rho sigma (i,j)=b"
  shows "coeff (ramified_weight_component_polynomial l rho sigma b T) j=ramified_pbw_coeff l T i j"
proof -
  have numerator: "b-int l*sigma*int j=rho*i"
    using grade by (simp add: ramified_weight_def)
  show ?thesis by (simp only: ramified_weight_component_coeff numerator) (simp add: rho)
qed

lemma ramified_weight_component_zero_iff:
  assumes rho: "rho\<noteq>0"
  shows "ramified_weight_component_polynomial l rho sigma b T=0 \<longleftrightarrow>
    (\<forall>i j. ramified_weight l rho sigma (i,j)=b \<longrightarrow> ramified_pbw_coeff l T i j=0)"
proof
  assume zero: "ramified_weight_component_polynomial l rho sigma b T=0"
  show "\<forall>i j. ramified_weight l rho sigma (i,j)=b \<longrightarrow> ramified_pbw_coeff l T i j=0"
  proof (intro allI impI)
    fix i j assume grade: "ramified_weight l rho sigma (i,j)=b"
    have coefficient:
      "coeff (ramified_weight_component_polynomial l rho sigma b T) j=ramified_pbw_coeff l T i j"
      by (rule ramified_weight_component_coeff_on_grade[OF rho grade])
    show "ramified_pbw_coeff l T i j=0" using coefficient by (simp only: zero coeff_0)
  qed
next
  assume all: "\<forall>i j. ramified_weight l rho sigma (i,j)=b \<longrightarrow> ramified_pbw_coeff l T i j=0"
  show "ramified_weight_component_polynomial l rho sigma b T=0"
  proof (rule poly_eqI)
    fix j
    show "coeff (ramified_weight_component_polynomial l rho sigma b T) j=coeff (0::complex poly) j"
    proof (cases "rho dvd b-int l*sigma*int j")
      case False then show ?thesis
        by (simp only: ramified_weight_component_coeff False if_False coeff_0)
    next
      case True
      let ?i = "(b-int l*sigma*int j) div rho"
      have grade: "ramified_weight l rho sigma (?i,j)=b"
        by (simp add: ramified_weight_def dvd_mult_div_cancel[OF True])
      have zero: "ramified_pbw_coeff l T ?i j=0" using all grade by blast
      show ?thesis by (simp only: ramified_weight_component_coeff True if_True zero coeff_0)
    qed
  qed
qed

lemma ramified_weight_component_at_degree:
  assumes l: "0<l" and rho: "0<rho" and T: "T\<in>ramified_operator_algebra l"
  shows "ramified_weight_component_polynomial l rho sigma (ramified_weight_deg l rho sigma T) T=
    ramified_top_face_polynomial l rho sigma T"
proof (rule poly_eqI)
  fix j
  have rho_ne: "rho\<noteq>0" using rho by arith
  let ?b = "ramified_weight_deg l rho sigma T"
  let ?t = "ramified_pbw_top_laurent l T j"
  let ?num = "?b-int l*sigma*int j"
  show "coeff (ramified_weight_component_polynomial l rho sigma ?b T) j=
    coeff (ramified_top_face_polynomial l rho sigma T) j"
  proof (cases "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)")
    case False
    then show ?thesis by (simp add: ramified_weight_component_coeff
      ramified_top_face_polynomial_coeff ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)
  next
    case True
    note outer_key = True
    have topnz: "ramified_pbw_coeff l T ?t j\<noteq>0"
      using ramified_pbw_top_laurent_mem[OF True]
      by (simp only: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff; simp)
    have topsupport: "(?t,j)\<in>ramified_pbw_support l T"
      using ramified_pbw_support_mem_iff[OF l T] topnz by blast
    have upper: "rho*?t+int l*sigma*int j\<le>?b"
      using ramified_weight_deg_upper[OF topsupport, where rho=rho and sigma=sigma]
      by (simp only: ramified_weight_def fst_conv snd_conv)
    show ?thesis
    proof (cases "rho*?t+int l*sigma*int j=?b")
      case True
      note top_equal = True
      have num: "?num=rho*?t" using top_equal by arith
      show ?thesis by (simp add: ramified_weight_component_coeff ramified_top_face_polynomial_coeff
        outer_key top_equal num rho_ne)
    next
      case False
      note top_unequal = False
      have strict: "rho*?t+int l*sigma*int j<?b" using upper top_unequal by arith
      have componentzero: "coeff (ramified_weight_component_polynomial l rho sigma ?b T) j=0"
      proof (cases "rho dvd ?num")
        case False
        then show ?thesis by (simp only: ramified_weight_component_coeff False if_False)
      next
        case True
        note divides = True
        have reconstruct: "rho*(?num div rho)=?num"
          by (rule dvd_mult_div_cancel[OF divides])
        have products: "rho*?t<rho*(?num div rho)" using strict reconstruct by arith
        have above: "?t<?num div rho" using products
          by (simp only: mult_less_cancel_left_pos[OF rho])
        have zero: "ramified_pbw_coeff l T (?num div rho) j=0"
          using laurent_upper_coeff_zero_above[OF ramified_pbw_top_laurent_upper above]
          by (simp only: ramified_pbw_coeff_def)
        show ?thesis by (simp only: ramified_weight_component_coeff divides if_True zero)
      qed
      show ?thesis
        by (simp only: componentzero ramified_top_face_polynomial_coeff outer_key if_True
            top_unequal if_False)
    qed
  qed
qed

section \<open>Polynomial Finite Cut Word Bounds\<close>

lemma polynomial_finite_cut_signed_weight_bound:
  assumes l: "0<l" and R: "R\<in>(weyl_algebra::complex poly_operator set)"
    and coordinates: "\<And>e. e\<in>biv_support (pbw_symbol R) \<Longrightarrow> fst e\<le>J \<and> snd e\<le>J"
    and history: "admissible_ramified_history l cuts"
    and support: "(i,j)\<in>ramified_pbw_support l (finite_cut_image l cuts R)"
  shows "abs (ramified_weight l rho sigma (i,j))\<le>
    int l*((int(length cuts)+1)*abs rho+abs sigma)*int J"
proof -
  let ?T = "polynomial_ramified_lift l R"
  have order: "n\<le>J" if key: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l ?T)" for n
  proof -
    have point: "(ramified_pbw_top_laurent l ?T n,n)\<in>ramified_pbw_support l ?T"
      by (rule ramified_pbw_top_laurent_support[OF key])
    obtain u where source: "(u,n)\<in>biv_support (pbw_symbol R)"
      using point by (simp only: polynomialRamifiedLift_support_iff_symbol[OF l R]) blast
    show ?thesis using coordinates[OF source] by simp
  qed
  have box: "0\<le>k \<and> k\<le>int l*int J"
    if key: "k\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l ?T) n)" for n k
  proof -
    have coeffnz: "ramified_pbw_coeff l ?T k n\<noteq>0"
      using key by (simp only: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff; simp)
    have point: "(k,n)\<in>ramified_pbw_support l ?T"
      using coeffnz ramified_pbw_support_mem_iff[OF l polynomial_ramified_lift_carrier] by blast
    obtain u where index: "k=int l*int u" and source: "(u,n)\<in>biv_support (pbw_symbol R)"
      using point by (simp only: polynomialRamifiedLift_support_iff_symbol[OF l R]) blast
    have uJ: "u\<le>J" using coordinates[OF source] by simp
    have bound: "int l*int u\<le>int l*int J" by (rule mult_left_mono) (use uJ in auto)
    show ?thesis by (simp only: index) (use bound in auto)
  qed
  have cut_support: "(i,j)\<in>ramified_pbw_support l (ramified_finite_cut_aut l cuts ?T)"
    using support by (simp only: finite_cut_image_def)
  show ?thesis
    by (rule ramified_finite_cut_aut_signed_weight_bound[OF l polynomial_ramified_lift_carrier order box history cut_support])
qed

lemma ramified_span_signed_weight_abs_le:
  assumes l: "0<l" and generators: "\<And>x. x\<in>A \<Longrightarrow> x\<in>ramified_operator_algebra l"
    and bounds: "\<And>x i j. x\<in>A \<Longrightarrow> (i,j)\<in>ramified_pbw_support l x \<Longrightarrow>
      abs(ramified_weight l rho sigma (i,j))\<le>B"
    and span: "T\<in>ramified_operator_vector.span A"
  shows "T\<in>ramified_operator_algebra l \<and>
    (\<forall>p\<in>ramified_pbw_support l T. abs(ramified_weight l rho sigma p)\<le>B)"
proof -
  have property: "T\<in>ramified_operator_algebra l \<and>
    (\<forall>i j. B<abs(ramified_weight l rho sigma (i,j)) \<longrightarrow> ramified_pbw_coeff l T i j=0)"
    using span
  proof (induction rule: ramified_operator_vector.span_induct_alt)
    case base
    have zero_carrier: "(0::laurent_operator)\<in>ramified_operator_algebra l"
      unfolding ramified_operator_algebra_def by (rule laurent_adjoin_zero)
    have zero_coeff: "ramified_pbw_coeff l (0::laurent_operator) i j=0" for i j
      by (simp only: ramified_pbw_coeff_def ramified_pbw_coeffs_zero[OF l] Poly_Mapping.lookup_zero)
    show ?case by (intro conjI zero_carrier allI impI zero_coeff)
  next
    case (step c x y)
    have xc: "x\<in>ramified_operator_algebra l" by (rule generators[OF step.hyps(1)])
    have yc: "y\<in>ramified_operator_algebra l" using step.IH by blast
    have sc: "normal_smult c x\<in>ramified_operator_algebra l" by (rule ramified_algebra_smult[OF xc])
    have sumc: "normal_smult c x+y\<in>ramified_operator_algebra l"
      by (rule ramified_algebra_add[OF sc yc])
    have xzero: "ramified_pbw_coeff l x i j=0"
      if excessive: "B<abs(ramified_weight l rho sigma (i,j))" for i j
    proof (rule ccontr)
      assume nonzero: "ramified_pbw_coeff l x i j\<noteq>0"
      have support: "(i,j)\<in>ramified_pbw_support l x"
        using nonzero ramified_pbw_support_mem_iff[OF l xc] by blast
      have "abs(ramified_weight l rho sigma (i,j))\<le>B" by (rule bounds[OF step.hyps(1) support])
      then show False using excessive by arith
    qed
    have yzero: "ramified_pbw_coeff l y i j=0"
      if excessive: "B<abs(ramified_weight l rho sigma(i,j))" for i j
      using step.IH excessive by blast
    have sumzero: "ramified_pbw_coeff l (normal_smult c x+y) i j=0"
      if excessive: "B<abs(ramified_weight l rho sigma(i,j))" for i j
    proof -
      have coefficient: "ramified_pbw_coeff l (normal_smult c x+y) i j=
        c*ramified_pbw_coeff l x i j+ramified_pbw_coeff l y i j"
        by (simp only: ramified_pbw_coeff_def ramified_pbw_coeffs_add[OF l sc yc]
          Poly_Mapping.lookup_add ramified_pbw_coeffs_smult[OF l xc] ramified_pbw_smult_lookup laurent_smult_lookup)
      show ?thesis
        by (simp only: coefficient xzero[OF excessive] yzero[OF excessive] mult_zero_right add_0)
    qed
    have normalized: "(\<lambda>a. normal_smult c x a+y a)=normal_smult c x+y"
      by (rule ext) simp
    have result: "normal_smult c x+y\<in>ramified_operator_algebra l \<and>
      (\<forall>i j. B<abs(ramified_weight l rho sigma(i,j)) \<longrightarrow> ramified_pbw_coeff l (normal_smult c x+y) i j=0)"
      by (intro conjI sumc allI impI) (rule sumzero)
    show ?case by (rule result)
  qed
  have carrier: "T\<in>ramified_operator_algebra l" using property by blast
  have bound: "abs(ramified_weight l rho sigma p)\<le>B"
    if support: "p\<in>ramified_pbw_support l T" for p
  proof (rule ccontr)
    assume excessive: "\<not>abs(ramified_weight l rho sigma p)\<le>B"
    obtain i j where pair: "p=(i,j)" by (cases p) auto
    have coefficient: "ramified_pbw_coeff l T i j\<noteq>0"
      using support by (simp only: pair ramified_pbw_support_mem_iff[OF l carrier]; simp)
    have over: "B<abs(ramified_weight l rho sigma (i,j))"
      using excessive by (simp only: pair; arith)
    have zero: "ramified_pbw_coeff l T i j=0" using property over by blast
    show False using coefficient zero by contradiction
  qed
  show ?thesis using carrier bound by blast
qed

lemma rectangular_finite_cut_word_span_signed_bound:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    and hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    and history: "admissible_ramified_history l cuts"
    and T: "T\<in>ramified_operator_vector.span (rectangular_finite_cut_words l cuts P Q N M)"
  shows "T\<in>ramified_operator_algebra l \<and>
    (\<forall>p\<in>ramified_pbw_support l T. abs(ramified_weight l rho sigma p)\<le>
      int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((N+M)*D))"
proof -
  have generator: "x\<in>ramified_operator_algebra l \<and>
    (\<forall>p\<in>ramified_pbw_support l x. abs(ramified_weight l rho sigma p)\<le>
      int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((N+M)*D))"
    if member: "x\<in>rectangular_finite_cut_words l cuts P Q N M" for x
  proof -
    have image: "x\<in>(\<lambda>d. finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))) ` ({..<N}\<times>{..<M})"
      using member by (simp only: rectangular_finite_cut_words_def)
    obtain d where xd: "x=finite_cut_image l cuts (op_comp (P^^fst d) (Q^^snd d))"
      and d: "d\<in>{..<N}\<times>{..<M}" by (rule imageE[OF image])
    let ?R = "op_comp (P^^fst d) (Q^^snd d)"
    have R: "?R\<in>weyl_algebra" by (rule exact_word_carrier[OF P Q])
    have ij: "fst d*D+snd d*D\<le>(N+M)*D"
    proof -
      have i: "fst d\<le>N" and j: "snd d\<le>M" using d by auto
      have im: "fst d*D\<le>N*D" by (rule mult_right_mono[OF i]) simp
      have jm: "snd d*D\<le>M*D" by (rule mult_right_mono[OF j]) simp
      show ?thesis using add_mono[OF im jm] by (simp add: distrib_right)
    qed
    have coordinates: "fst e\<le>(N+M)*D \<and> snd e\<le>(N+M)*D"
      if e: "e\<in>biv_support (pbw_symbol ?R)" for e
    proof -
      have coord: "fst e\<le>fst d*D+snd d*D \<and> snd e\<le>fst d*D+snd d*D"
        by (rule symbol_word_coordinate_le[OF P Q hP hQ e])
      have first: "fst e\<le>(N+M)*D" by (rule order_trans[OF conjunct1[OF coord] ij])
      have second: "snd e\<le>(N+M)*D" by (rule order_trans[OF conjunct2[OF coord] ij])
      show ?thesis by (rule conjI[OF first second])
    qed
    have bounds:
      "abs(ramified_weight l rho sigma p)\<le>int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((N+M)*D)"
      if support: "p\<in>ramified_pbw_support l x" for p
    proof -
      obtain i j where pair: "p=(i,j)" by (cases p) auto
      have supported: "(i,j)\<in>ramified_pbw_support l (finite_cut_image l cuts ?R)"
        using support by (simp only: pair xd)
      show ?thesis
        by (simp only: pair;
            rule polynomial_finite_cut_signed_weight_bound[OF l R coordinates history supported])
    qed
    have carrier: "x\<in>ramified_operator_algebra l"
      by (simp only: xd; rule finite_cut_image_carrier[OF l])
    show ?thesis using carrier bounds by blast
  qed
  show ?thesis by (rule ramified_span_signed_weight_abs_le[OF l _ _ T]) (use generator in blast)+
qed

section \<open>Ramified Homogeneous Polynomial Realization\<close>

definition ramifiedPolynomialFaceData :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex poly \<Rightarrow> ramified_pbw_coefficients" where
  "ramifiedPolynomialFaceData l rho sigma b f=
    (\<Sum>j\<in>polynomial_support f. Poly_Mapping.single j
      (Poly_Mapping.single ((b-int l*sigma*int j) div rho) (coeff f j)))"

definition ramifiedPolynomialFace where
  "ramifiedPolynomialFace l rho sigma b f=ramified_normal_eval l (ramifiedPolynomialFaceData l rho sigma b f)"

lemma ramifiedPolynomialFaceData_lookup:
  "Poly_Mapping.lookup (ramifiedPolynomialFaceData l rho sigma b f) j=
    Poly_Mapping.single ((b-int l*sigma*int j) div rho) (coeff f j)"
proof -
  have collapse: "Poly_Mapping.lookup (ramifiedPolynomialFaceData l rho sigma b f) j=
    (if j\<in>polynomial_support f then
      Poly_Mapping.single ((b-int l*sigma*int j) div rho) (coeff f j) else 0)"
    by (simp only: ramifiedPolynomialFaceData_def Poly_Mapping.lookup_sum
      Poly_Mapping.lookup_single when_def sum.delta[OF polynomial_support_finite])
  show ?thesis by (simp only: collapse) (simp add: polynomial_support_def)
qed

lemma ramifiedPolynomialFace_carrier:
  "ramifiedPolynomialFace l rho sigma b f\<in>ramified_operator_algebra l"
unfolding ramifiedPolynomialFace_def ramified_normal_eval_def
proof (rule ramified_algebra_sum[OF Poly_Mapping.finite_keys])
  fix j
  assume "j\<in>Poly_Mapping.keys (ramifiedPolynomialFaceData l rho sigma b f)"
  show "laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup (ramifiedPolynomialFaceData l rho sigma b f) j))
    (ramified_derivative l ^^ j)\<in>ramified_operator_algebra l"
    using normal_atom_mem normal_span_le_operator by blast
qed

lemma ramifiedPolynomialFace_coeff:
  assumes l: "0<l"
  shows "ramified_pbw_coeff l (ramifiedPolynomialFace l rho sigma b f) i j=
    (if (b-int l*sigma*int j) div rho=i then coeff f j else 0)"
proof -
  have data:
    "ramified_pbw_coeffs l (ramifiedPolynomialFace l rho sigma b f)=ramifiedPolynomialFaceData l rho sigma b f"
    by (rule ramified_pbw_coeffs_eq_of_eval[OF l ramifiedPolynomialFace_carrier])
      (simp only: ramifiedPolynomialFace_def)
  show ?thesis by (simp add: ramified_pbw_coeff_def data ramifiedPolynomialFaceData_lookup
    Poly_Mapping.lookup_single when_def)
qed

lemma ramifiedPolynomialFace_support_iff:
  assumes l: "0<l"
  shows "(i,j)\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f) \<longleftrightarrow>
    coeff f j\<noteq>0 \<and> i=(b-int l*sigma*int j) div rho"
  by (simp only: ramified_pbw_support_mem_iff[OF l ramifiedPolynomialFace_carrier]
    ramifiedPolynomialFace_coeff[OF l]) auto

lemma ramifiedPolynomialFace_support_weight:
  assumes l: "0<l" and lattice: "PolynomialWeightLattice rho (int l*sigma) b f"
    and support: "p\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f)"
  shows "ramified_weight l rho sigma p=b"
proof -
  obtain i j where p: "p=(i,j)" by (cases p) auto
  have supported: "(i,j)\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f)"
    using support by (simp only: p)
  have data: "coeff f j\<noteq>0 \<and> i=(b-int l*sigma*int j) div rho"
    by (rule iffD1[OF ramifiedPolynomialFace_support_iff[OF l] supported])
  have coefficient: "coeff f j\<noteq>0" by (rule conjunct1[OF data])
  have index: "i=(b-int l*sigma*int j) div rho" by (rule conjunct2[OF data])
  have divides: "rho dvd b-int l*sigma*int j"
    using lattice coefficient by (simp add: PolynomialWeightLattice_def)
  have cancel: "rho*((b-int l*sigma*int j) div rho)=b-int l*sigma*int j"
    by (rule dvd_mult_div_cancel[OF divides])
  show ?thesis using cancel by (simp only: p ramified_weight_def fst_conv snd_conv index; arith)
qed

lemma ramifiedPolynomialFace_component:
  assumes l: "0<l" and lattice: "PolynomialWeightLattice rho (int l*sigma) b f"
  shows "ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)=f"
proof (rule poly_eqI)
  fix j
  have occupied: "coeff f j\<noteq>0 \<Longrightarrow> rho dvd b-int l*sigma*int j"
    using lattice by (simp add: PolynomialWeightLattice_def)
  show "coeff (ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)) j=coeff f j"
    using occupied
      by (simp only: ramified_weight_component_coeff ramifiedPolynomialFace_coeff[OF l] if_True)
      (auto split: if_splits)
qed

lemma ramifiedPolynomialFace_ne_zero:
  assumes l: "0<l" and f: "f\<noteq>0" and lattice: "PolynomialWeightLattice rho (int l*sigma) b f"
  shows "ramifiedPolynomialFace l rho sigma b f\<noteq>0"
proof
  assume zero: "ramifiedPolynomialFace l rho sigma b f=0"
  have componentzero: "ramified_weight_component_polynomial l rho sigma b (0::laurent_operator)=0"
    by (rule poly_eqI)
       (simp add: ramified_weight_component_coeff ramified_pbw_coeff_def
           ramified_pbw_coeffs_zero[OF l])
  have identity:
    "ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)=f"
    by (rule ramifiedPolynomialFace_component[OF l lattice])
  have "f=0"
  proof -
    have "f=ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)"
      by (rule identity[symmetric])
    also have "...=ramified_weight_component_polynomial l rho sigma b (0::laurent_operator)"
      by (simp only: zero)
    also have "...=0" by (rule componentzero)
    finally show ?thesis .
  qed
  then show False using f by contradiction
qed

lemma ramifiedPolynomialFace_weight:
  assumes l: "0<l" and f: "f\<noteq>0" and lattice: "PolynomialWeightLattice rho (int l*sigma) b f"
  shows "ramified_weight_deg l rho sigma (ramifiedPolynomialFace l rho sigma b f)=b"
proof -
  have nonzero: "ramifiedPolynomialFace l rho sigma b f\<noteq>0"
    by (rule ramifiedPolynomialFace_ne_zero[OF l f lattice])
  have nonempty: "ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f)\<noteq>{}"
    by (rule ramified_pbw_support_nonempty_of_ne_zero[OF l ramifiedPolynomialFace_carrier nonzero])
  obtain p where p: "p\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f)"
    using nonempty by blast
  show ?thesis
  proof (rule ramified_weight_deg_eq_of_attained_upper)
    show "\<exists>p\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f). ramified_weight l rho sigma p=b"
      by (intro bexI[of _ p] p ramifiedPolynomialFace_support_weight[OF l lattice p])
    show "\<forall>p\<in>ramified_pbw_support l (ramifiedPolynomialFace l rho sigma b f). ramified_weight l rho sigma p\<le>b"
      using ramifiedPolynomialFace_support_weight[OF l lattice] by blast
  qed
qed

lemma ramifiedPolynomialFace_top_face:
  assumes l: "0<l" and rho: "0<rho" and f: "f\<noteq>0"
    and lattice: "PolynomialWeightLattice rho (int l*sigma) b f"
  shows "ramified_top_face_polynomial l rho sigma (ramifiedPolynomialFace l rho sigma b f)=f"
proof -
  have identity: "ramified_weight_component_polynomial l rho sigma
    (ramified_weight_deg l rho sigma (ramifiedPolynomialFace l rho sigma b f))
    (ramifiedPolynomialFace l rho sigma b f)=ramified_top_face_polynomial l rho sigma (ramifiedPolynomialFace l rho sigma b f)"
    by (rule ramified_weight_component_at_degree[OF l rho ramifiedPolynomialFace_carrier])
  have degree: "ramified_weight_deg l rho sigma (ramifiedPolynomialFace l rho sigma b f)=b"
    by (rule ramifiedPolynomialFace_weight[OF l f lattice])
  have component:
    "ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)=f"
    by (rule ramifiedPolynomialFace_component[OF l lattice])
  have "ramified_top_face_polynomial l rho sigma (ramifiedPolynomialFace l rho sigma b f)=
    ramified_weight_component_polynomial l rho sigma (ramified_weight_deg l rho sigma (ramifiedPolynomialFace l rho sigma b f))
      (ramifiedPolynomialFace l rho sigma b f)" by (rule identity[symmetric])
  also have "...=ramified_weight_component_polynomial l rho sigma b (ramifiedPolynomialFace l rho sigma b f)"
    by (simp only: degree)
  also have "...=f" by (rule component)
  finally show ?thesis .
qed

section \<open>Ramified Restricted Weight Filtration\<close>

definition ramifiedRestrictedWeightBelow where
  "ramifiedRestrictedWeightBelow l S rho sigma b=
    {T\<in>S. \<forall>i j. b\<le>ramified_weight l rho sigma (i,j) \<longrightarrow> ramified_pbw_coeff l T i j=0}"

lemma ramifiedRestrictedWeightBelow_mono:
  "b\<le>d \<Longrightarrow> ramifiedRestrictedWeightBelow l S rho sigma b\<subseteq>ramifiedRestrictedWeightBelow l S rho sigma d"
  unfolding ramifiedRestrictedWeightBelow_def by auto

lemma ramifiedRestrictedWeightBelow_subspace:
  assumes l: "0<l" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
  shows "ramified_operator_vector.subspace (ramifiedRestrictedWeightBelow l S rho sigma b)"
proof (unfold ramified_operator_vector.subspace_def, intro conjI)
  have zeroS: "0\<in>S" using S by (simp add: ramified_operator_vector.subspace_def)
  show "0\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    using zeroS
      by (simp add: ramifiedRestrictedWeightBelow_def ramified_pbw_coeff_def
          ramified_pbw_coeffs_zero[OF l])
  show "\<forall>x\<in>ramifiedRestrictedWeightBelow l S rho sigma b. \<forall>y\<in>ramifiedRestrictedWeightBelow l S rho sigma b.
    x+y\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
  proof (intro ballI)
    fix x y assume x: "x\<in>ramifiedRestrictedWeightBelow l S rho sigma b" and y: "y\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    have xS: "x\<in>S" and yS: "y\<in>S" using x y by (auto simp: ramifiedRestrictedWeightBelow_def)
    have xc: "x\<in>ramified_operator_algebra l" and yc: "y\<in>ramified_operator_algebra l"
      using carrier xS yS by blast+
    have sumS: "x+y\<in>S" by (rule ramified_operator_vector.subspace_add[OF S xS yS])
    show "x+y\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
      using sumS x y
        by (auto simp: ramifiedRestrictedWeightBelow_def ramified_pbw_coeff_def
            ramified_pbw_coeffs_add[OF l xc yc] Poly_Mapping.lookup_add)
  qed
  show "\<forall>c. \<forall>x\<in>ramifiedRestrictedWeightBelow l S rho sigma b.
    normal_smult c x\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
  proof (intro allI ballI)
    fix c x assume x: "x\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    have xS: "x\<in>S" using x by (simp add: ramifiedRestrictedWeightBelow_def)
    have xc: "x\<in>ramified_operator_algebra l" using carrier xS by blast
    have scaleS: "normal_smult c x\<in>S" by (rule ramified_operator_vector.subspace_scale[OF S xS])
    show "normal_smult c x\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
      using scaleS x
        by (auto simp: ramifiedRestrictedWeightBelow_def ramified_pbw_coeff_def
            ramified_pbw_coeffs_smult[OF l xc])
  qed
qed

lemma ramifiedRestrictedWeightComponent_kernel:
  assumes rho: "rho\<noteq>0"
  shows "{T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1).
    ramified_weight_component_polynomial l rho sigma b T=0}=
    ramifiedRestrictedWeightBelow l S rho sigma b"
proof (rule set_eqI)
  fix T
  show "T\<in>{T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1).
    ramified_weight_component_polynomial l rho sigma b T=0} \<longleftrightarrow> T\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
  proof
    assume member: "T\<in>{T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1).
      ramified_weight_component_polynomial l rho sigma b T=0}"
    have TS: "T\<in>S" using member by (simp add: ramifiedRestrictedWeightBelow_def)
    have zero_grade: "\<forall>i j. ramified_weight l rho sigma(i,j)=b \<longrightarrow> ramified_pbw_coeff l T i j=0"
      using member
        ramified_weight_component_zero_iff[OF rho, where l=l and sigma=sigma and b=b and T=T]
        by blast
    have upper_zero: "b+1\<le>ramified_weight l rho sigma(i,j) \<Longrightarrow> ramified_pbw_coeff l T i j=0" for i j
      using member by (simp add: ramifiedRestrictedWeightBelow_def)
    have zero: "ramified_pbw_coeff l T i j=0" if bound: "b\<le>ramified_weight l rho sigma(i,j)" for i j
    proof (cases "ramified_weight l rho sigma(i,j)=b")
      case True show ?thesis using zero_grade True by blast
    next
      case False
      have above: "b+1\<le>ramified_weight l rho sigma(i,j)" using bound False by arith
      show ?thesis by (rule upper_zero[OF above])
    qed
    show "T\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
      using TS zero by (simp add: ramifiedRestrictedWeightBelow_def)
  next
    assume member: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    have upper: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma(b+1)"
      by (rule subsetD[OF ramifiedRestrictedWeightBelow_mono member]) simp
    have zero_grade: "\<forall>i j. ramified_weight l rho sigma(i,j)=b \<longrightarrow> ramified_pbw_coeff l T i j=0"
      using member by (auto simp: ramifiedRestrictedWeightBelow_def)
    have zero: "ramified_weight_component_polynomial l rho sigma b T=0"
      using ramified_weight_component_zero_iff[OF rho, where l=l and sigma=sigma and b=b and T=T]
        zero_grade
        by blast
    show "T\<in>{T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1).
      ramified_weight_component_polynomial l rho sigma b T=0}" using upper zero by simp
  qed
qed

lemma ramifiedRestrictedWeightBelow_eq_bot:
  assumes l: "0<l" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and lower: "\<And>T i j. T\<in>S \<Longrightarrow> ramified_weight l rho sigma (i,j)<b \<Longrightarrow> ramified_pbw_coeff l T i j=0"
  shows "ramifiedRestrictedWeightBelow l S rho sigma b={0}"
proof (rule set_eqI)
  fix T
  have zero: "T=0" if member: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
  proof -
    have TS: "T\<in>S" using member by (simp add: ramifiedRestrictedWeightBelow_def)
    have Tc: "T\<in>ramified_operator_algebra l" using carrier TS by blast
    have zc: "(0::laurent_operator)\<in>ramified_operator_algebra l"
      unfolding ramified_operator_algebra_def by (rule laurent_adjoin_zero)
    show ?thesis
    proof (rule ramifiedOperator_eq_of_pbwCoeff[OF l Tc zc])
      fix i j
      have coeffzero: "ramified_pbw_coeff l T i j=0"
      proof (cases "ramified_weight l rho sigma (i,j)<b")
        case True show ?thesis by (rule lower[OF TS True])
      next
        case False show ?thesis using member False by (simp add: ramifiedRestrictedWeightBelow_def)
      qed
      show "ramified_pbw_coeff l T i j=ramified_pbw_coeff l 0 i j"
        by (simp only: coeffzero; simp only: ramified_pbw_coeff_def ramified_pbw_coeffs_zero[OF l]
            Poly_Mapping.lookup_zero)
    qed
  qed
  have zeroS: "0\<in>S" using S by (simp add: ramified_operator_vector.subspace_def)
  have memberzero: "0\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    using zeroS
      by (simp add: ramifiedRestrictedWeightBelow_def ramified_pbw_coeff_def
          ramified_pbw_coeffs_zero[OF l])
  show "T\<in>ramifiedRestrictedWeightBelow l S rho sigma b \<longleftrightarrow> T\<in>{0}"
    using zero memberzero by blast
qed

lemma ramifiedRestrictedWeightBelow_eq_top:
  assumes upper: "\<And>T i j. T\<in>S \<Longrightarrow> b\<le>ramified_weight l rho sigma (i,j) \<Longrightarrow> ramified_pbw_coeff l T i j=0"
  shows "ramifiedRestrictedWeightBelow l S rho sigma b=S"
  using upper unfolding ramifiedRestrictedWeightBelow_def by auto

lemma ramified_restricted_component_span_extension:
  assumes l: "0<l" and rho: "rho\<noteq>0" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and lower: "ramifiedRestrictedWeightBelow l S rho sigma b\<subseteq>ramified_operator_vector.span A"
    and t: "t\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    and image: "\<And>T. T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1) \<Longrightarrow>
      \<exists>c. ramified_weight_component_polynomial l rho sigma b T=
        smult c (ramified_weight_component_polynomial l rho sigma b t)"
  shows "ramifiedRestrictedWeightBelow l S rho sigma (b+1)\<subseteq>ramified_operator_vector.span (insert t A)"
proof
  fix T assume T: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
  obtain c where c: "ramified_weight_component_polynomial l rho sigma b T=
    smult c (ramified_weight_component_polynomial l rho sigma b t)" using image[OF T] by blast
  let ?d = "T-normal_smult c t"
  have subspace:
    "ramified_operator_vector.subspace (ramifiedRestrictedWeightBelow l S rho sigma (b+1))"
    by (rule ramifiedRestrictedWeightBelow_subspace[OF l S carrier])
  have upper: "?d\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    by (intro ramified_operator_vector.subspace_diff[OF subspace] T
        ramified_operator_vector.subspace_scale[OF subspace t])
  have TS: "T\<in>S" and tS: "t\<in>S" using T t by (auto simp: ramifiedRestrictedWeightBelow_def)
  have Tc: "T\<in>ramified_operator_algebra l" and tc: "t\<in>ramified_operator_algebra l"
    using carrier TS tS by blast+
  have scaled: "normal_smult c t\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_smult[OF tc])
  have zero: "ramified_weight_component_polynomial l rho sigma b ?d=0"
  proof (rule poly_eqI)
    fix j
    have ce: "coeff (ramified_weight_component_polynomial l rho sigma b T) j=
      coeff (smult c (ramified_weight_component_polynomial l rho sigma b t)) j"
      by (rule arg_cong[OF c])
    show "coeff (ramified_weight_component_polynomial l rho sigma b ?d) j=coeff (0::complex poly) j"
      using ce by (simp add: ramified_weight_component_coeff ramified_pbw_coeff_def
        ramified_pbw_coeffs_diff[OF l Tc scaled] ramified_pbw_coeffs_smult[OF l tc] Poly_Mapping.lookup_minus split: if_splits)
  qed
  have d: "?d\<in>ramifiedRestrictedWeightBelow l S rho sigma b"
    using upper zero
      ramifiedRestrictedWeightComponent_kernel[OF rho, where S=S and l=l and sigma=sigma and b=b]
      by blast
  have ds: "?d\<in>ramified_operator_vector.span (insert t A)"
    using lower d ramified_operator_vector.span_mono[of A "insert t A"] by blast
  have ts: "normal_smult c t\<in>ramified_operator_vector.span (insert t A)"
    by (intro ramified_operator_vector.span_scale ramified_operator_vector.span_base) simp
  have "?d+normal_smult c t\<in>ramified_operator_vector.span (insert t A)"
    by (rule ramified_operator_vector.span_add[OF ds ts])
  then show "T\<in>ramified_operator_vector.span (insert t A)" by simp
qed

lemma ramified_finite_restricted_filtration_spanning:
  fixes S :: "laurent_operator set"
  assumes l: "0<l" and rho: "rho\<noteq>0" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and bottom: "ramifiedRestrictedWeightBelow l S rho sigma a={0}"
    and step: "\<And>k. k<n \<Longrightarrow> \<exists>t\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int k+1).
      \<forall>p\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int k+1). \<exists>c.
        ramified_weight_component_polynomial l rho sigma (a+int k) p=
          smult c (ramified_weight_component_polynomial l rho sigma (a+int k) t)"
  shows "\<exists>A. finite A \<and> card A\<le>n \<and>
    ramifiedRestrictedWeightBelow l S rho sigma (a+int n)\<subseteq>ramified_operator_vector.span A"
  using step
proof (induction n)
  case 0
  show ?case by (intro exI[of _ "{}"])
    (simp add: bottom ramified_operator_vector.span_zero)
next
  case (Suc n)
  obtain A where A: "finite A" "card A\<le>n"
    "ramifiedRestrictedWeightBelow l S rho sigma (a+int n)\<subseteq>ramified_operator_vector.span A"
    using Suc.IH Suc.prems by force
  obtain t where t: "t\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int n+1)"
    and image: "\<forall>p\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int n+1). \<exists>c.
      ramified_weight_component_polynomial l rho sigma (a+int n) p=
        smult c (ramified_weight_component_polynomial l rho sigma (a+int n) t)"
    using Suc.prems[of n] by auto
  have subset: "ramifiedRestrictedWeightBelow l S rho sigma (a+int (Suc n))\<subseteq>
      ramified_operator_vector.span (insert t A)"
    using ramified_restricted_component_span_extension[OF l rho S carrier A(3) t] image
    by (simp add: algebra_simps)
  have card: "card (insert t A)\<le>Suc n" using A(1,2) by (simp add: card_insert_if)
  show ?case by (intro exI[of _ "insert t A"]) (use A card subset in auto)
qed

lemma ramified_finite_restricted_filtration_rank_le:
  fixes S :: "laurent_operator set"
  assumes l: "0<l" and rho: "rho\<noteq>0" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and bottom: "ramifiedRestrictedWeightBelow l S rho sigma a={0}"
    and step: "\<And>k. k<n \<Longrightarrow> \<exists>t\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int k+1).
      \<forall>p\<in>ramifiedRestrictedWeightBelow l S rho sigma (a+int k+1). \<exists>c.
        ramified_weight_component_polynomial l rho sigma (a+int k) p=
          smult c (ramified_weight_component_polynomial l rho sigma (a+int k) t)"
  shows "ramified_operator_vector.dim (ramifiedRestrictedWeightBelow l S rho sigma (a+int n))\<le>n"
proof -
  obtain A where A: "finite A" "card A\<le>n"
    "ramifiedRestrictedWeightBelow l S rho sigma (a+int n)\<subseteq>ramified_operator_vector.span A"
    using ramified_finite_restricted_filtration_spanning[OF l rho S carrier bottom step] by blast
  show ?thesis using ramified_operator_vector.dim_le_card[OF A(3) A(1)] A(2) by arith
qed

section \<open>Ramified Filtered Centralizer Rank\<close>

definition ramified_face_centralization where
  "ramified_face_centralization l rho sigma P T=
    [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
      ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma T)-
    [:of_int (ramified_weight_deg l rho sigma T)/(of_nat l*of_int rho):]*
      pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma T"

lemma ramified_below_nonzero_component_degree:
  assumes l: "0<l" and rho: "0<rho" and T: "T\<in>ramified_operator_algebra l"
    and below: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    and component: "ramified_weight_component_polynomial l rho sigma b T\<noteq>0"
  shows "ramified_weight_deg l rho sigma T=b"
proof -
  have rhone: "rho\<noteq>0" using rho by simp
  have exists: "\<exists>i j. ramified_weight l rho sigma (i,j)=b \<and> ramified_pbw_coeff l T i j\<noteq>0"
    using component
      ramified_weight_component_zero_iff[OF rhone, where l=l and sigma=sigma and b=b and T=T]
      by blast
  obtain i j where grade: "ramified_weight l rho sigma (i,j)=b" and coeff: "ramified_pbw_coeff l T i j\<noteq>0"
    using exists by blast
  have supported: "(i,j)\<in>ramified_pbw_support l T"
    using coeff ramified_pbw_support_mem_iff[OF l T] by blast
  show ?thesis
  proof (rule ramified_weight_deg_eq_of_attained_upper)
    show "\<exists>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p=b"
      by (intro bexI[of _ "(i,j)"] grade supported)
    show "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>b"
    proof (intro ballI)
      fix p assume p: "p\<in>ramified_pbw_support l T"
      obtain i j where pair: "p=(i,j)" by (cases p) auto
      have coeff: "ramified_pbw_coeff l T i j\<noteq>0"
        using p by (simp only: pair ramified_pbw_support_mem_iff[OF l T]; simp)
      have vanishes: "b+1\<le>ramified_weight l rho sigma (i,j) \<Longrightarrow> ramified_pbw_coeff l T i j=0"
        using below by (simp add: ramifiedRestrictedWeightBelow_def)
      have bound: "ramified_weight l rho sigma (i,j)\<le>b"
      proof (rule ccontr)
        assume "\<not>ramified_weight l rho sigma (i,j)\<le>b"
        then have above: "b+1\<le>ramified_weight l rho sigma (i,j)" by arith
        show False using vanishes[OF above] coeff by contradiction
      qed
      show "ramified_weight l rho sigma p\<le>b" by (simp only: pair bound)
    qed
  qed
qed

lemma ramified_filtered_component_centralizes:
  assumes l: "0<l" and rho: "0<rho" and T: "T\<in>ramified_operator_algebra l"
    and below: "T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    and central: "ramified_face_centralization l rho sigma P T=0"
  shows "[:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
    ramified_top_face_polynomial l rho sigma P*pderiv (ramified_weight_component_polynomial l rho sigma b T)-
    [:of_int b/(of_nat l*of_int rho):]*pderiv (ramified_top_face_polynomial l rho sigma P)*
      ramified_weight_component_polynomial l rho sigma b T=0"
proof (cases "ramified_weight_component_polynomial l rho sigma b T=0")
  case True then show ?thesis by simp
next
  case False
  have degree: "ramified_weight_deg l rho sigma T=b"
    by (rule ramified_below_nonzero_component_degree[OF l rho T below False])
  have face:
    "ramified_weight_component_polynomial l rho sigma b T=ramified_top_face_polynomial l rho sigma T"
    using ramified_weight_component_at_degree[where sigma=sigma, OF l rho T] by (simp only: degree)
  show ?thesis using central by (simp only: ramified_face_centralization_def degree face)
qed

lemma ramified_filtered_centralizer_component_representative:
  assumes l: "0<l" and rho: "0<rho" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and P: "P\<in>ramified_operator_algebra l" and Pnz: "P\<noteq>0"
    and m: "ramified_weight_deg l rho sigma P\<noteq>0"
    and central: "\<And>T. T\<in>S \<Longrightarrow> ramified_face_centralization l rho sigma P T=0"
  shows "\<exists>t\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1).
    \<forall>T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1). \<exists>c.
      ramified_weight_component_polynomial l rho sigma b T=
        smult c (ramified_weight_component_polynomial l rho sigma b t)"
proof (cases "\<exists>t\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1). ramified_weight_component_polynomial l rho sigma b t\<noteq>0")
  case True
  then obtain t where t: "t\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    and tnz: "ramified_weight_component_polynomial l rho sigma b t\<noteq>0" by blast
  have coefficient: "(of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho)::complex)\<noteq>0"
    using l rho m by simp
  have Pface: "ramified_top_face_polynomial l rho sigma P\<noteq>0"
    by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
  have equation: "[:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
    ramified_top_face_polynomial l rho sigma P*pderiv (ramified_weight_component_polynomial l rho sigma b U)-
    [:of_int b/(of_nat l*of_int rho):]*pderiv (ramified_top_face_polynomial l rho sigma P)*
      ramified_weight_component_polynomial l rho sigma b U=0"
    if member: "U\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)" for U
  proof -
    have US: "U\<in>S" using member by (simp add: ramifiedRestrictedWeightBelow_def)
    have U: "U\<in>ramified_operator_algebra l" using carrier US by blast
    show ?thesis by (rule ramified_filtered_component_centralizes[OF l rho U member central[OF US]])
  qed
  have ratio: "\<exists>c. ramified_weight_component_polynomial l rho sigma b U=
    smult c (ramified_weight_component_polynomial l rho sigma b t)"
    if U: "U\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)" for U
  proof -
    obtain c where c: "ramified_weight_component_polynomial l rho sigma b U=
      [:c:]*ramified_weight_component_polynomial l rho sigma b t"
      using weighted_derivative_kernel_scalar_ratio[OF coefficient Pface tnz equation[OF U] equation[OF t]]
        by blast
    show ?thesis by (intro exI[of _ c]) (use c in \<open>simp\<close>)
  qed
  show ?thesis using t ratio by blast
next
  case False
  have zeroS: "0\<in>S" using S by (simp add: ramified_operator_vector.subspace_def)
  have zero: "0\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    using zeroS
      by (simp add: ramifiedRestrictedWeightBelow_def ramified_pbw_coeff_def
          ramified_pbw_coeffs_zero[OF l])
  have allzero: "ramified_weight_component_polynomial l rho sigma b U=0"
    if "U\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)" for U
    using False that by blast
  show ?thesis
  proof (intro bexI[of _ 0] zero ballI)
    fix U assume U: "U\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+1)"
    show "\<exists>c. ramified_weight_component_polynomial l rho sigma b U=
      smult c (ramified_weight_component_polynomial l rho sigma b 0)"
      by (intro exI[of _ 0]) (simp only: allzero[OF U] smult_0_left)
  qed
qed

lemma ramified_top_centralizer_finrank_le_interval:
  assumes l: "0<l" and rho: "0<rho" and S: "ramified_operator_vector.subspace S"
    and carrier: "S\<subseteq>ramified_operator_algebra l"
    and P: "P\<in>ramified_operator_algebra l" and Pnz: "P\<noteq>0"
    and m: "ramified_weight_deg l rho sigma P\<noteq>0"
    and lower: "\<And>T i j. T\<in>S \<Longrightarrow> ramified_weight l rho sigma (i,j)<b \<Longrightarrow> ramified_pbw_coeff l T i j=0"
    and upper:
      "\<And>T i j. T\<in>S \<Longrightarrow> b+int N\<le>ramified_weight l rho sigma (i,j) \<Longrightarrow> ramified_pbw_coeff l T i j=0"
    and central: "\<And>T. T\<in>S \<Longrightarrow> ramified_face_centralization l rho sigma P T=0"
  shows "ramified_operator_vector.dim S\<le>N"
proof -
  have rhone: "rho\<noteq>0" using rho by simp
  have bottom: "ramifiedRestrictedWeightBelow l S rho sigma b={0}"
    by (rule ramifiedRestrictedWeightBelow_eq_bot[OF l S carrier lower])
  have top: "ramifiedRestrictedWeightBelow l S rho sigma (b+int N)=S"
    by (rule ramifiedRestrictedWeightBelow_eq_top[OF upper])
  have step: "\<exists>t\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+int k+1).
    \<forall>T\<in>ramifiedRestrictedWeightBelow l S rho sigma (b+int k+1). \<exists>c.
      ramified_weight_component_polynomial l rho sigma (b+int k) T=
        smult c (ramified_weight_component_polynomial l rho sigma (b+int k) t)" for k
    by (rule ramified_filtered_centralizer_component_representative[OF l rho S carrier P Pnz m central])
  show ?thesis
    using ramified_finite_restricted_filtration_rank_le[OF l rhone S carrier bottom, of N] step
    by (simp only: top)
qed

section \<open>Finite Cut Word Span Recovery\<close>

lemma finite_cut_image_add:
  assumes l: "0<l" and R: "R\<in>(weyl_algebra::complex poly_operator set)" and S: "S\<in>weyl_algebra"
  shows "finite_cut_image l cuts (R+S)=finite_cut_image l cuts R+finite_cut_image l cuts S"
  by (simp only: finite_cut_image_def polynomial_ramified_lift_add[OF l R S]
    finite_cut_aut_add[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier])

lemma finite_cut_normal_ordered_word_mem_adjoin:
  "op_comp (P^^i) (Q^^j)\<in>op_adjoin {P,Q}"
  by (intro op_adjoin.comp op_adjoin_power op_adjoin.generator) auto

lemma rectangular_finite_cut_word_span_recovery:
  fixes P Q :: "complex poly_operator"
  assumes l: "0<l" and P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hp: "p\<in>ramified_operator_vector.span (rectangular_finite_cut_words l cuts P Q N M)"
  shows "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and> finite_cut_image l cuts T=p"
proof -
  have nested: "op_adjoin {P,Q}\<subseteq>weyl_algebra"
    by (rule weyl_nested_adjoin) (use P Q in auto)
  have generator: "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and> finite_cut_image l cuts T=x"
    if "x\<in>rectangular_finite_cut_words l cuts P Q N M" for x
  proof -
    have member_image:
      "x\<in>(\<lambda>k. finite_cut_image l cuts (op_comp (P^^fst k) (Q^^snd k))) ` ({..<N}\<times>{..<M})"
      using that by (simp only: rectangular_finite_cut_words_def)
    obtain k where xk: "x=finite_cut_image l cuts (op_comp (P^^fst k) (Q^^snd k))"
      and k: "k\<in>{..<N}\<times>{..<M}"
      by (rule imageE[OF member_image])
    obtain i j where keq: "k=(i,j)" by (cases k) auto
    have x: "x=finite_cut_image l cuts (op_comp (P^^i) (Q^^j))"
      using xk by (simp only: keq fst_conv snd_conv)
    have mem: "op_comp (P^^i) (Q^^j)\<in>op_adjoin {P,Q}"
      by (rule finite_cut_normal_ordered_word_mem_adjoin)
    show ?thesis by (intro exI[of _ "op_comp (P^^i) (Q^^j)"] conjI)
      (use mem nested x in auto)
  qed
  show ?thesis using hp
  proof (induction rule: ramified_operator_vector.span_induct_alt)
    case base
    have zero_weyl: "(0::complex poly_operator)\<in>weyl_algebra"
      unfolding weyl_algebra_def by (rule op_adjoin_zero)
    have zero_adjoin: "(0::complex poly_operator)\<in>op_adjoin {P,Q}"
      by (rule op_adjoin_zero)
    have zero_symbol: "finite_cut_image l cuts (0::complex poly_operator)=(0::laurent_operator)"
      by (rule finite_cut_image_zero[OF l])
    show ?case by (intro exI[of _ "0::complex poly_operator"] conjI
      zero_weyl zero_adjoin zero_symbol)
  next
    case (step c x y)
    obtain T where T: "T\<in>weyl_algebra" "T\<in>op_adjoin {P,Q}" "finite_cut_image l cuts T=x"
      using generator[OF step.hyps(1)] by blast
    obtain U where U: "U\<in>weyl_algebra" "U\<in>op_adjoin {P,Q}" "finite_cut_image l cuts U=y"
      using step.IH by blast
    let ?S = "\<lambda>r. smult c (T r)"
    have S: "?S\<in>weyl_algebra" by (rule weyl_scalar_closed[OF T(1)])
    have adjoin: "?S+U\<in>op_adjoin {P,Q}"
      by (intro op_adjoin.add op_adjoin_smult T(2) U(2))
    have carrier: "?S+U\<in>weyl_algebra"
      using S U(1) unfolding weyl_algebra_def by (rule op_adjoin.add)
    have symbol: "finite_cut_image l cuts (?S+U)=normal_smult c x+y"
      by (simp only: finite_cut_image_add[OF l S U(1)] finite_cut_image_smult[OF l T(1)]
          T(3) U(3))
    show ?case by (intro exI[of _ "?S+U"] conjI carrier adjoin symbol)
  qed
qed

end
