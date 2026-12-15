theory Exact_Pair_Word_Symbols
  imports Weyl_PBW_Core Bivariate_Weighted_Symbols
begin

text \<open>Derivative-stable bivariate kernels and exact-pair word derivatives, evaluation,
and linear independence.\<close>

section \<open>Exact Pair Word Derivatives\<close>

lemma exact_word_linear_add_image:
  "poly_linear T \<Longrightarrow> T (p+q)=T p+T q"
  unfolding poly_linear_def by blast
lemma exact_word_linear_smult_image:
  "poly_linear T \<Longrightarrow> T (smult c p)=smult c (T p)"
  unfolding poly_linear_def by blast

lemma exact_word_linear_diff_image:
  assumes "poly_linear T"
  shows "T (p-q)=T p-T q"
proof -
  have scalar: "T (smult (-1) q)=smult (-1) (T q)"
    using assms unfolding poly_linear_def by blast
  have negative: "T (-q)= -T q" using scalar by simp
  show ?thesis by (simp only: diff_conv_add_uminus exact_word_linear_add_image[OF assms] negative)
qed

lemma commutator_one_power_succ:
  fixes U V :: "complex poly_operator"
  assumes V: "poly_linear V"
    and exact: "op_comp U V-op_comp V U=id"
  shows "op_comp U (V^^Suc n)-op_comp (V^^Suc n) U =
    (\<lambda>p. smult (of_nat (Suc n)) ((V^^n) p))"
proof -
  have recurrence: "U (V p)=V (U p)+p" for p
    using fun_cong[OF exact, of p] by (simp add: op_comp_def minus_apply diff_eq_eq add.commute)
  have equation: "U ((V^^Suc n) p)=(V^^Suc n) (U p)+smult (of_nat (Suc n)) ((V^^n) p)" for p
  proof (induction n arbitrary: p)
    case 0
    show ?case using recurrence[of p] by simp
  next
    case (Suc n)
    have step: "U (V ((V^^Suc n) p))=V (U ((V^^Suc n) p))+(V^^Suc n) p"
      by (rule recurrence)
    have bump: "smult (of_nat (Suc n)+1) t=smult (of_nat (Suc n)) t+t" for t :: "complex poly"
      by (simp only: smult_add_left smult_1_left)
    have stage: "U (V ((V^^Suc n) p))=V ((V^^Suc n) (U p))+
      smult (of_nat (Suc n)) (V ((V^^n) p))+(V^^Suc n) p"
      by (simp only: step Suc.IH exact_word_linear_add_image[OF V]
          exact_word_linear_smult_image[OF V])
    show ?case
      using stage by (simp only: funpow.simps(2) comp_apply of_nat_Suc
        smult_add_left smult_1_left add.assoc add.commute add.left_commute)
  qed
  show ?thesis by (rule ext) (simp only: op_comp_def minus_apply equation; simp)
qed

lemma exact_pair_commutator_Q_word:
  fixes P Q :: "complex poly_operator"
  assumes P: "poly_linear P"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "op_comp Q (op_comp (P^^Suc i) (Q^^j))-
    op_comp (op_comp (P^^Suc i) (Q^^j)) Q =
    (\<lambda>p. smult (of_nat (Suc i)) (op_comp (P^^i) (Q^^j) p))"
proof -
  have powers: "Q ((Q^^j) p)=(Q^^j) (Q p)" for p
    by (simp add: funpow_swap1)
  have transport: "Q ((P^^Suc i) r)-(P^^Suc i) (Q r)=smult (of_nat (Suc i)) ((P^^i) r)" for r
    using fun_cong[OF commutator_one_power_succ[OF P exact, where n=i], of r]
    by (simp add: op_comp_def)
  show ?thesis by (rule ext) (simp only: op_comp_def fun_diff_def powers[symmetric] transport)
qed


lemma commutator_neg_one_power_succ:
  fixes U V :: "complex poly_operator"
  assumes V: "poly_linear V"
    and exact: "op_comp U V-op_comp V U= -id"
  shows "op_comp U (V^^Suc n)-op_comp (V^^Suc n) U =
    (\<lambda>p. -smult (of_nat (Suc n)) ((V^^n) p))"
proof -
  have recurrence: "U (V p)=V (U p)-p" for p
    using fun_cong[OF exact, of p]
      by (simp add: op_comp_def minus_apply uminus_apply diff_eq_eq eq_diff_eq add.commute)
  have equation: "U ((V^^Suc n) p)=(V^^Suc n) (U p)-smult (of_nat (Suc n)) ((V^^n) p)" for p
  proof (induction n arbitrary: p)
    case 0
    show ?case using recurrence[of p] by simp
  next
    case (Suc n)
    have step: "U (V ((V^^Suc n) p))=V (U ((V^^Suc n) p))-(V^^Suc n) p"
      by (rule recurrence)
    have bump: "smult (of_nat (Suc n)+1) t=smult (of_nat (Suc n)) t+t" for t :: "complex poly"
      by (simp only: smult_add_left smult_1_left)
    have stage: "U (V ((V^^Suc n) p))=V ((V^^Suc n) (U p))-
      smult (of_nat (Suc n)) (V ((V^^n) p))-(V^^Suc n) p"
      by (simp only: step Suc.IH exact_word_linear_diff_image[OF V]
          exact_word_linear_smult_image[OF V])
    show ?case
      using stage by (simp only: funpow.simps(2) comp_apply of_nat_Suc
        smult_add_left smult_1_left diff_diff_add add.assoc add.commute add.left_commute)
  qed
  show ?thesis by (rule ext) (simp only: op_comp_def minus_apply equation; simp)
qed

lemma exact_pair_commutator_P_word:
  fixes P Q :: "complex poly_operator"
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "op_comp P (op_comp (P^^i) (Q^^Suc j))-
    op_comp (op_comp (P^^i) (Q^^Suc j)) P =
    (\<lambda>p. -smult (of_nat (Suc j)) (op_comp (P^^i) (Q^^j) p))"
proof -
  have reverse: "op_comp P Q-op_comp Q P= -id"
    using arg_cong[OF exact, where f="\<lambda>T. -T"] by simp
  have transport: "P ((Q^^Suc j) r)-(Q^^Suc j) (P r)= -smult (of_nat (Suc j)) ((Q^^j) r)" for r
    using fun_cong[OF commutator_neg_one_power_succ[OF Q reverse, where n=j], of r]
    by (simp add: op_comp_def)
  have powers: "P ((P^^i) r)=(P^^i) (P r)" for r by (simp add: funpow_swap1)
  have linear: "poly_linear (P^^i)" by (rule poly_linear_power[OF P])
  show ?thesis
  proof (rule ext)
    fix p
    have "P ((P^^i) ((Q^^Suc j) p))-(P^^i) ((Q^^Suc j) (P p))=
      (P^^i) (P ((Q^^Suc j) p)-(Q^^Suc j) (P p))"
      by (simp only: powers exact_word_linear_diff_image[OF linear])
    also have "...= -smult (of_nat (Suc j)) ((P^^i) ((Q^^j) p))"
    proof -
      have scalar: "(P^^i) (smult (-of_nat (Suc j)) ((Q^^j) p))=
        smult (-of_nat (Suc j)) ((P^^i) ((Q^^j) p))"
        using linear unfolding poly_linear_def by blast
      show ?thesis
        by (simp only: transport smult_minus_left[symmetric] scalar)
    qed
    finally show "(op_comp P (op_comp (P^^i) (Q^^Suc j))-
      op_comp (op_comp (P^^i) (Q^^Suc j)) P) p=
      (\<lambda>p. -smult (of_nat (Suc j)) (op_comp (P^^i) (Q^^j) p)) p"
      by (simp only: op_comp_def fun_diff_def)
  qed
qed

section \<open>Derivative Stable Kernel\<close>

definition bivariate_total_degree :: "complex bivariate \<Rightarrow> nat" where
  "bivariate_total_degree f = Max (insert 0 ((\<lambda>d. fst d+snd d) ` biv_support f))"

lemma bivariate_support_total_degree_bound:
  assumes "d\<in>biv_support f"
  shows "fst d+snd d\<le>bivariate_total_degree f"
  unfolding bivariate_total_degree_def
  by (rule Max_ge) (use assms in auto)

lemma bivariate_pderiv_support_total_degree_bound:
  assumes "d\<in>biv_support (biv_deriv is_y f)"
  shows "fst d+snd d+1\<le>bivariate_total_degree f"
proof -
  obtain i j where d: "d=(i,j)" by (cases d) auto
  show ?thesis
  proof (cases is_y)
    case True
    have source: "(i,Suc j)\<in>biv_support f"
      using assms by (auto simp: d True biv_deriv_def biv_support_def biv_dy_coeff)
    show ?thesis using bivariate_support_total_degree_bound[OF source] by (simp add: d)
  next
    case False
    have source: "(Suc i,j)\<in>biv_support f"
      using assms by (auto simp: d False biv_deriv_def biv_support_def biv_dx_coeff)
    show ?thesis using bivariate_support_total_degree_bound[OF source] by (simp add: d)
  qed
qed

lemma bivariate_pderiv_totalDegree_lt:
  assumes nonzero: "biv_deriv is_y f\<noteq>0"
  shows "bivariate_total_degree (biv_deriv is_y f)<bivariate_total_degree f"
proof -
  have nonempty: "biv_support (biv_deriv is_y f)\<noteq>{}"
  proof
    assume empty: "biv_support (biv_deriv is_y f)={}"
    have "biv_deriv is_y f=0"
      by (rule biv_eqI) (use empty in \<open>auto simp: biv_support_def\<close>)
    then show False using nonzero by blast
  qed
  obtain d where d: "d\<in>biv_support (biv_deriv is_y f)" using nonempty by blast
  have positive: "0<bivariate_total_degree f"
    using bivariate_pderiv_support_total_degree_bound[OF d] by arith
  have bound: "bivariate_total_degree (biv_deriv is_y f)\<le>bivariate_total_degree f-1"
    unfolding bivariate_total_degree_def[of "biv_deriv is_y f"]
  proof (rule Max.boundedI)
    show "finite (insert 0 ((\<lambda>d. fst d+snd d) ` biv_support (biv_deriv is_y f)))" by simp
    show "insert 0 ((\<lambda>d. fst d+snd d) ` biv_support (biv_deriv is_y f))\<noteq>{}" by simp
    fix x assume "x\<in>insert 0 ((\<lambda>d. fst d+snd d) ` biv_support (biv_deriv is_y f))"
    then consider "x=0" | d where "d\<in>biv_support (biv_deriv is_y f)" "x=fst d+snd d" by auto
    then show "x\<le>bivariate_total_degree f-1"
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2
      show ?thesis using bivariate_pderiv_support_total_degree_bound[OF 2(1)] 2(2) by arith
    qed
  qed
  show ?thesis using bound positive by arith
qed

lemma bivariate_zero_partials_constant:
  fixes f :: "complex bivariate"
  assumes dx: "biv_dx f=0" and dy: "biv_dy f=0"
  shows "f=biv_monom (biv_coeff f 0 0) 0 0"
proof (rule biv_eqI)
  fix i j
  have xzero: "biv_coeff f (Suc k) l=0" for k l
    using arg_cong[OF dx, where f="\<lambda>p. biv_coeff p k l"]
    by (simp only: biv_dx_coeff biv_coeff_zero mult_eq_0_iff of_nat_eq_0_iff; simp)
  have yzero: "biv_coeff f k (Suc l)=0" for k l
    using arg_cong[OF dy, where f="\<lambda>p. biv_coeff p k l"]
    by (simp only: biv_dy_coeff biv_coeff_zero mult_eq_0_iff of_nat_eq_0_iff; simp)
  show "biv_coeff f i j=biv_coeff (biv_monom (biv_coeff f 0 0) 0 0) i j"
    by (cases i; cases j) (simp_all add: xzero yzero)
qed

lemma bivariate_linearMap_injective_of_derivative_stable_kernel:
  fixes L :: "complex bivariate \<Rightarrow> 'v::ab_group_add"
  assumes difference: "\<And>f g. L (f-g)=L f-L g"
    and stable: "\<And>f is_y. L f=0 \<Longrightarrow> L (biv_deriv is_y f)=0"
    and constants: "\<And>c. L (biv_monom c 0 0)=0 \<Longrightarrow> c=0"
  shows "inj L"
proof -
  have kernel: "f=0" if "L f=0" for f
  proof -
    have descend: "\<And>f. bivariate_total_degree f=n \<Longrightarrow> L f=0 \<Longrightarrow> f=0" for n
    proof (induction n rule: less_induct)
      case (less n)
      have partials: "biv_deriv is_y f=0" for is_y
      proof (rule ccontr)
        assume nz: "biv_deriv is_y f\<noteq>0"
        have lower: "bivariate_total_degree (biv_deriv is_y f)<n"
          using bivariate_pderiv_totalDegree_lt[OF nz] less.prems(1) by simp
        have zero: "biv_deriv is_y f=0"
          by (rule less.IH[OF lower refl]) (rule stable[OF less.prems(2)])
        show False using nz zero by blast
      qed
      have dx: "biv_dx f=0" and dy: "biv_dy f=0"
        using partials[of False] partials[of True] by (simp_all add: biv_deriv_def)
      have constant_form: "f=biv_monom (biv_coeff f 0 0) 0 0"
        by (rule bivariate_zero_partials_constant[OF dx dy])
      have Lconstant: "L (biv_monom (biv_coeff f 0 0) 0 0)=0"
        using arg_cong[OF constant_form, where f=L] less.prems(2) by simp
      have c0: "biv_coeff f 0 0=0" by (rule constants[OF Lconstant])
      show ?case using constant_form c0 by (metis biv_monom_zero)
    qed
    show ?thesis by (rule descend[OF refl that])
  qed
  show ?thesis
  proof (rule injI)
    fix f g assume "L f=L g"
    then have "L (f-g)=0" by (simp only: difference diff_self)
    then have "f-g=0" by (rule kernel)
    then show "f=g" by simp
  qed
qed

section \<open>Exact Pair Word Evaluation\<close>

definition wordEvaluation :: "complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow>
  complex bivariate \<Rightarrow> complex poly_operator" where
  "wordEvaluation P Q f = (\<Sum>d\<in>biv_support f.
    (\<lambda>r. smult (biv_coeff f (fst d) (snd d)) (op_comp (P^^fst d) (Q^^snd d) r)))"

lemma wordEvaluation_on_finite_support_bound:
  assumes finite: "finite S" and bound: "biv_support f\<subseteq>S"
  shows "wordEvaluation P Q f = (\<Sum>d\<in>S.
    (\<lambda>r. smult (biv_coeff f (fst d) (snd d)) (op_comp (P^^fst d) (Q^^snd d) r)))"
  unfolding wordEvaluation_def
proof (rule sum.mono_neutral_cong_left[OF finite bound])
  show "\<forall>d\<in>S-biv_support f.
    (\<lambda>r. smult (biv_coeff f (fst d) (snd d)) (op_comp (P^^fst d) (Q^^snd d) r))=0"
    by (auto simp: biv_support_def)
  show "(\<lambda>r. smult (biv_coeff f (fst d) (snd d)) (op_comp (P^^fst d) (Q^^snd d) r))=
    (\<lambda>r. smult (biv_coeff f (fst d) (snd d)) (op_comp (P^^fst d) (Q^^snd d) r))"
    if "d\<in>biv_support f" for d by (rule refl)
qed

lemma wordEvaluation_monomial:
  "wordEvaluation P Q (biv_monom c i j)=(\<lambda>r. smult c (op_comp (P^^i) (Q^^j) r))"
proof -
  have bound: "biv_support (biv_monom c i j)\<subseteq>{(i,j)}"
    by (auto simp: biv_support_def)
  have finite: "finite {(i,j)}" by simp
  show ?thesis by (simp only: wordEvaluation_on_finite_support_bound[OF finite bound]; simp)
qed

lemma wordEvaluation_C:
  "wordEvaluation P Q (biv_monom c 0 0)=op_scalar c"
  by (simp add: wordEvaluation_monomial op_scalar_def)

lemma word_operator_sum_apply:
  "(\<Sum>d\<in>S. T d) r=(\<Sum>d\<in>S. T d r)" for T :: "'i\<Rightarrow>complex poly_operator"
  by (induction S rule: infinite_finite_induct) simp_all


lemma wordEvaluation_add:
  "wordEvaluation P Q (f+g)=wordEvaluation P Q f+wordEvaluation P Q g"
proof -
  let ?S = "biv_support f\<union>biv_support g"
  have finite: "finite ?S" by simp
  have fg: "biv_support (f+g)\<subseteq>?S" by (auto simp: biv_support_def)
  have f: "biv_support f\<subseteq>?S" and g: "biv_support g\<subseteq>?S" by auto
  show ?thesis
    by (simp only: wordEvaluation_on_finite_support_bound[OF finite fg]
      wordEvaluation_on_finite_support_bound[OF finite f]
      wordEvaluation_on_finite_support_bound[OF finite g] biv_coeff_add;
      simp add: smult_add_left word_operator_sum_apply sum.distrib fun_eq_iff)
qed

lemma wordEvaluation_diff:
  "wordEvaluation P Q (f-g)=wordEvaluation P Q f-wordEvaluation P Q g"
proof -
  let ?S = "biv_support f\<union>biv_support g"
  have finite: "finite ?S" by simp
  have fg: "biv_support (f-g)\<subseteq>?S" by (auto simp: biv_support_def)
  have f: "biv_support f\<subseteq>?S" and g: "biv_support g\<subseteq>?S" by auto
  show ?thesis
    by (simp only: wordEvaluation_on_finite_support_bound[OF finite fg]
      wordEvaluation_on_finite_support_bound[OF finite f]
      wordEvaluation_on_finite_support_bound[OF finite g] biv_coeff_diff;
      simp add: smult_diff_left word_operator_sum_apply sum_subtractf fun_eq_iff)
qed

lemma wordEvaluation_zero [simp]: "wordEvaluation P Q 0=0"
  by (simp add: wordEvaluation_def)

lemma wordEvaluation_sum:
  "wordEvaluation P Q (\<Sum>d\<in>S. f d)=(\<Sum>d\<in>S. wordEvaluation P Q (f d))"
  by (induction S rule: infinite_finite_induct) (simp_all add: wordEvaluation_add)

lemma wordEvaluation_constants_kernel:
  assumes "wordEvaluation P Q (biv_monom c 0 0)=0"
  shows "c=0"
proof -
  have scalar: "op_scalar c=0" using assms by (simp only: wordEvaluation_C)
  have "smult c (1::complex poly)=0" using fun_cong[OF scalar, of 1]
    by (simp add: op_scalar_def)
  then show ?thesis by simp
qed



lemma word_biv_dx_sum:
  "biv_dx (\<Sum>d\<in>S. f d)=(\<Sum>d\<in>S. biv_dx (f d))"
  by (rule biv_eqI) (simp add: biv_dx_coeff biv_coeff_sum sum_distrib_left)
lemma word_biv_dy_sum:
  "biv_dy (\<Sum>d\<in>S. f d)=(\<Sum>d\<in>S. biv_dy (f d))"
  by (rule biv_eqI) (simp add: biv_dy_coeff biv_coeff_sum sum_distrib_left)

lemma wordEvaluation_pderiv_x_monomial:
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "wordEvaluation P Q (biv_dx (biv_monom c i j))=
    op_comp Q (wordEvaluation P Q (biv_monom c i j))-
    op_comp (wordEvaluation P Q (biv_monom c i j)) Q"
proof (cases i)
  case 0
  show ?thesis by (rule ext)
    (use Q in \<open>simp add: 0 biv_dx_monom wordEvaluation_monomial
      op_comp_def poly_linear_def funpow_swap1\<close>)
next
  case (Suc k)
  show ?thesis
  proof (rule ext)
    fix r
    note scaled = arg_cong[OF fun_cong[OF exact_pair_commutator_Q_word[OF P exact, where i=k and j=j], of r], where f="smult c"]
    show "wordEvaluation P Q (biv_dx (biv_monom c i j)) r=
      (op_comp Q (wordEvaluation P Q (biv_monom c i j))-
      op_comp (wordEvaluation P Q (biv_monom c i j)) Q) r"
      using scaled Q by (simp add: Suc biv_dx_monom wordEvaluation_monomial
        op_comp_def poly_linear_def smult_diff_right mult.commute)
  qed
qed

lemma wordEvaluation_pderiv_y_monomial:
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "wordEvaluation P Q (biv_dy (biv_monom c i j))=
    -(op_comp P (wordEvaluation P Q (biv_monom c i j))-
    op_comp (wordEvaluation P Q (biv_monom c i j)) P)"
proof (cases j)
  case 0
  show ?thesis by (rule ext)
    (use P in \<open>simp add: 0 biv_dy_monom wordEvaluation_monomial
      op_comp_def poly_linear_def funpow_swap1\<close>)
next
  case (Suc k)
  show ?thesis
  proof (rule ext)
    fix r
    note scaled = arg_cong[OF fun_cong[OF exact_pair_commutator_P_word[OF P Q exact, where i=i and j=k], of r], where f="\<lambda>p. -smult c p"]
    show "wordEvaluation P Q (biv_dy (biv_monom c i j)) r=
      (-(op_comp P (wordEvaluation P Q (biv_monom c i j))-
      op_comp (wordEvaluation P Q (biv_monom c i j)) P)) r"
      using scaled P by (simp add: Suc biv_dy_monom wordEvaluation_monomial
        op_comp_def poly_linear_def smult_diff_right mult.commute)
  qed
qed

lemma wordEvaluation_pderiv_x:
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "wordEvaluation P Q (biv_dx f)=op_comp Q (wordEvaluation P Q f)-op_comp (wordEvaluation P Q f) Q"
proof -
  let ?m = "\<lambda>d. biv_monom (biv_coeff f (fst d) (snd d)) (fst d) (snd d)"
  have "wordEvaluation P Q (biv_dx f)=wordEvaluation P Q (biv_dx (\<Sum>d\<in>biv_support f. ?m d))"
    by (simp only: biv_reconstruct)
  also have "...=(\<Sum>d\<in>biv_support f. op_comp Q (wordEvaluation P Q (?m d))-op_comp (wordEvaluation P Q (?m d)) Q)"
    by (simp only: word_biv_dx_sum wordEvaluation_sum
        wordEvaluation_pderiv_x_monomial[OF P Q exact])
  also have "...=op_comp Q (\<Sum>d\<in>biv_support f. wordEvaluation P Q (?m d))-
    op_comp (\<Sum>d\<in>biv_support f. wordEvaluation P Q (?m d)) Q"
    by (rule ext)
       (simp add: op_comp_def word_operator_sum_apply poly_linear_sum[OF Q] sum_subtractf)
  also have "...=op_comp Q (wordEvaluation P Q f)-op_comp (wordEvaluation P Q f) Q"
    by (simp only: wordEvaluation_sum[symmetric] biv_reconstruct)
  finally show ?thesis .
qed

lemma wordEvaluation_pderiv_y:
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "wordEvaluation P Q (biv_dy f)= -(op_comp P (wordEvaluation P Q f)-op_comp (wordEvaluation P Q f) P)"
proof -
  let ?m = "\<lambda>d. biv_monom (biv_coeff f (fst d) (snd d)) (fst d) (snd d)"
  have "wordEvaluation P Q (biv_dy f)=wordEvaluation P Q (biv_dy (\<Sum>d\<in>biv_support f. ?m d))"
    by (simp only: biv_reconstruct)
  also have "...=(\<Sum>d\<in>biv_support f. -(op_comp P (wordEvaluation P Q (?m d))-op_comp (wordEvaluation P Q (?m d)) P))"
    by (simp only: word_biv_dy_sum wordEvaluation_sum
        wordEvaluation_pderiv_y_monomial[OF P Q exact])
  also have "...= -(op_comp P (\<Sum>d\<in>biv_support f. wordEvaluation P Q (?m d))-
    op_comp (\<Sum>d\<in>biv_support f. wordEvaluation P Q (?m d)) P)"
    by (rule ext)
       (simp add: op_comp_def word_operator_sum_apply poly_linear_sum[OF P] sum_subtractf)
  also have "...= -(op_comp P (wordEvaluation P Q f)-op_comp (wordEvaluation P Q f) P)"
    by (simp only: wordEvaluation_sum[symmetric] biv_reconstruct)
  finally show ?thesis .
qed

lemma wordEvaluation_injective:
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "inj (wordEvaluation P Q)"
proof (rule bivariate_linearMap_injective_of_derivative_stable_kernel)
  show "wordEvaluation P Q (f-g)=wordEvaluation P Q f-wordEvaluation P Q g" for f g
    by (rule wordEvaluation_diff)
  show "wordEvaluation P Q (biv_deriv is_y f)=0" if zero: "wordEvaluation P Q f=0" for f is_y
    by (cases is_y) (use P Q zero in \<open>simp_all add: biv_deriv_def
      wordEvaluation_pderiv_x[OF P Q exact] wordEvaluation_pderiv_y[OF P Q exact]
      op_comp_def poly_linear_zero_image\<close>)
  show "c=0" if "wordEvaluation P Q (biv_monom c 0 0)=0" for c
    by (rule wordEvaluation_constants_kernel[OF that])
qed

section \<open>Exact Pair Word Independence\<close>

lemma exact_pair_words_linearIndependent:
  fixes P Q :: "complex poly_operator"
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
    and finite: "finite S"
    and relation: "(\<Sum>d\<in>S. (\<lambda>r. smult (c d) (op_comp (P^^fst d) (Q^^snd d) r)))=0"
    and member: "d\<in>S"
  shows "c d=0"
proof -
  let ?f = "\<Sum>d\<in>S. biv_monom (c d) (fst d) (snd d)"
  have evaluated: "wordEvaluation P Q ?f=0"
    by (simp only: wordEvaluation_sum wordEvaluation_monomial relation)
  have fzero: "?f=0"
    by (rule injD[OF wordEvaluation_injective[OF P Q exact]])
       (simp only: evaluated wordEvaluation_zero)
  have coefficient: "biv_coeff ?f (fst d) (snd d)=0"
    by (simp only: fzero biv_coeff_zero)
  show ?thesis using coefficient member
    by (simp add: biv_sum_monom_coeff[OF finite])
qed

lemma exact_pair_rectangular_words_linearIndependent:
  fixes P Q :: "complex poly_operator"
  assumes P: "poly_linear P" and Q: "poly_linear Q"
    and exact: "op_comp Q P-op_comp P Q=id"
    and relation: "(\<Sum>d\<in>{..<N}\<times>{..<M}.
      (\<lambda>r. smult (c d) (op_comp (P^^fst d) (Q^^snd d) r)))=0"
    and member: "d\<in>{..<N}\<times>{..<M}"
  shows "c d=0"
  by (rule exact_pair_words_linearIndependent[OF P Q exact _ relation member]) simp

end
