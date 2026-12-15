theory Carrier_Weyl_Descent
  imports Weyl_PBW_Core "HOL-Library.Countable_Set" Typed_Field_Base_Change
    Bivariate_Weighted_Symbols
begin

text \<open>Division-subring closure, value-level carrier embeddings, linear systems, PBW
transport, ordered word descent, and conditional mass-six transfer.\<close>

section \<open>Division Subring Closure\<close>

text \<open>The generic carrier is a sub-division ring. No commutativity is
assumed: this matches Mathlib Subfield over DivisionRing, whereas the
HOL-Algebra subfield locale would impose commutativity.\<close>

definition division_subring_on :: "'a::division_ring set \<Rightarrow> bool" where
  "division_subring_on E \<longleftrightarrow>
    0 \<in> E \<and> 1 \<in> E \<and>
    (\<forall>x\<in>E. -x \<in> E) \<and> (\<forall>x\<in>E. inverse x \<in> E) \<and>
    (\<forall>x\<in>E. \<forall>y\<in>E. x+y \<in> E \<and> x*y \<in> E)"

fun division_closure_stage :: "'a::division_ring set \<Rightarrow> nat \<Rightarrow> 'a set" where
  "division_closure_stage S 0 = insert 0 (insert 1 S)"
| "division_closure_stage S (Suc n) = division_closure_stage S n \<union>
    uminus ` division_closure_stage S n \<union>
    inverse ` division_closure_stage S n \<union>
    (\<lambda>p. fst p + snd p) ` (division_closure_stage S n \<times> division_closure_stage S n) \<union>
    (\<lambda>p. fst p * snd p) ` (division_closure_stage S n \<times> division_closure_stage S n)"

definition division_closure :: "'a::division_ring set \<Rightarrow> 'a set" where
  "division_closure S = (\<Union>n. division_closure_stage S n)"

lemma division_closure_stage_step:
  "division_closure_stage S n \<subseteq> division_closure_stage S (Suc n)"
  by auto
lemma division_closure_stage_monotone:
  "mono (division_closure_stage S)"
  unfolding mono_iff_le_Suc by (intro allI division_closure_stage_step)
lemma division_closure_stage_mono:
  "n \<le> m \<Longrightarrow> division_closure_stage S n \<subseteq> division_closure_stage S m"
  by (rule monoD[OF division_closure_stage_monotone])
lemma division_closure_stage_member:
  "x \<in> division_closure_stage S n \<Longrightarrow> x \<in> division_closure S"
  unfolding division_closure_def by blast
lemma division_closure_generator:
  assumes "x \<in> S"
  shows "x \<in> division_closure S"
proof -
  have "x \<in> division_closure_stage S 0" using assms by simp
  then show ?thesis by (rule division_closure_stage_member)
qed
lemma division_closure_contains: "S \<subseteq> division_closure S"
  by (auto intro: division_closure_generator)
lemma division_closure_zero: "0 \<in> division_closure S"
proof -
  have "0 \<in> division_closure_stage S 0" by simp
  then show ?thesis by (rule division_closure_stage_member)
qed
lemma division_closure_one: "1 \<in> division_closure S"
proof -
  have "1 \<in> division_closure_stage S 0" by simp
  then show ?thesis by (rule division_closure_stage_member)
qed
lemma division_closure_neg:
  assumes "x \<in> division_closure S"
  shows "-x \<in> division_closure S"
proof -
  obtain n where x: "x \<in> division_closure_stage S n"
    using assms unfolding division_closure_def by blast
  have "-x \<in> division_closure_stage S (Suc n)" using x by auto
  then show ?thesis by (rule division_closure_stage_member)
qed
lemma division_closure_inverse:
  assumes "x \<in> division_closure S"
  shows "inverse x \<in> division_closure S"
proof -
  obtain n where x: "x \<in> division_closure_stage S n"
    using assms unfolding division_closure_def by blast
  have "inverse x \<in> division_closure_stage S (Suc n)" using x by auto
  then show ?thesis by (rule division_closure_stage_member)
qed
lemma division_closure_binary:
  assumes "x \<in> division_closure S" "y \<in> division_closure S"
  shows "x+y \<in> division_closure S \<and> x*y \<in> division_closure S"
proof -
  obtain n m where x: "x \<in> division_closure_stage S n" and y: "y \<in> division_closure_stage S m"
    using assms unfolding division_closure_def by blast
  have xn: "x \<in> division_closure_stage S (max n m)"
    using division_closure_stage_mono[where S=S and n=n and m="max n m"] x by auto
  have yn: "y \<in> division_closure_stage S (max n m)"
    using division_closure_stage_mono[where S=S and n=m and m="max n m"] y by auto
  have pair: "(x,y) \<in> division_closure_stage S (max n m) \<times> division_closure_stage S (max n m)"
    using xn yn by simp
  have add_image: "x+y \<in> (\<lambda>p. fst p + snd p) `
      (division_closure_stage S (max n m) \<times> division_closure_stage S (max n m))"
    using imageI[OF pair, of "\<lambda>p. fst p + snd p"] by simp
  have mult_image: "x*y \<in> (\<lambda>p. fst p * snd p) `
      (division_closure_stage S (max n m) \<times> division_closure_stage S (max n m))"
    using imageI[OF pair, of "\<lambda>p. fst p * snd p"] by simp
  have add_stage: "x+y \<in> division_closure_stage S (Suc (max n m))" using add_image by simp
  have mult_stage: "x*y \<in> division_closure_stage S (Suc (max n m))" using mult_image by simp
  show ?thesis
    by (intro conjI division_closure_stage_member[OF add_stage]
        division_closure_stage_member[OF mult_stage])
qed
lemma division_closure_add:
  "x \<in> division_closure S \<Longrightarrow> y \<in> division_closure S \<Longrightarrow> x+y \<in> division_closure S"
  using division_closure_binary by blast
lemma division_closure_mult:
  "x \<in> division_closure S \<Longrightarrow> y \<in> division_closure S \<Longrightarrow> x*y \<in> division_closure S"
  using division_closure_binary by blast
lemma division_closure_is_division_subring:
  "division_subring_on (division_closure S)"
  unfolding division_subring_on_def
  by (auto intro: division_closure_zero division_closure_one division_closure_neg
      division_closure_inverse division_closure_add division_closure_mult)

lemma division_closure_least:
  assumes E: "division_subring_on E" and S: "S \<subseteq> E"
  shows "division_closure S \<subseteq> E"
proof -
  have stage: "division_closure_stage S n \<subseteq> E" for n
  proof (induction n)
    case 0 show ?case using E S by (auto simp: division_subring_on_def)
  next
    case (Suc n)
    have binary: "a+b \<in> E \<and> a*b \<in> E"
      if "a \<in> division_closure_stage S n" "b \<in> division_closure_stage S n" for a b
    proof -
      have aE: "a \<in> E" by (rule subsetD[OF Suc.IH that(1)])
      have bE: "b \<in> E" by (rule subsetD[OF Suc.IH that(2)])
      show ?thesis using E aE bE unfolding division_subring_on_def by blast
    qed
    have add_closed: "a+b \<in> E"
      if "a \<in> division_closure_stage S n" "b \<in> division_closure_stage S n" for a b
      using binary[OF that] by blast
    have mult_closed: "a*b \<in> E"
      if "a \<in> division_closure_stage S n" "b \<in> division_closure_stage S n" for a b
      using binary[OF that] by blast
    show ?case using Suc.IH E by (auto simp: division_subring_on_def intro: add_closed mult_closed)
  qed
  show ?thesis using stage unfolding division_closure_def by blast
qed

lemma division_closure_intersection:
  "division_closure S = \<Inter>{E. division_subring_on E \<and> S \<subseteq> E}"
proof (rule subset_antisym)
  show "division_closure S \<subseteq> \<Inter>{E. division_subring_on E \<and> S \<subseteq> E}"
  proof (rule Inter_greatest)
    fix X assume X: "X \<in> {E. division_subring_on E \<and> S \<subseteq> E}"
    have closed: "division_subring_on X" and contains: "S \<subseteq> X" using X by auto
    show "division_closure S \<subseteq> X" by (rule division_closure_least[OF closed contains])
  qed
  show "\<Inter>{E. division_subring_on E \<and> S \<subseteq> E} \<subseteq> division_closure S"
    by (rule Inter_lower) (simp add: division_closure_is_division_subring division_closure_contains)
qed

lemma finite_division_closure_stage:
  "finite S \<Longrightarrow> finite (division_closure_stage S n)"
  by (induction n) simp_all
lemma countable_division_closure_stage:
  "countable S \<Longrightarrow> countable (division_closure_stage S n)"
  by (induction n) simp_all

theorem countable_division_closure:
  assumes "countable S"
  shows "countable (division_closure S)"
  unfolding division_closure_def
  by (intro countable_UN countableI_type countable_division_closure_stage assms)

section \<open>Carrier Field Embedding\<close>

locale dixmier_carrier_field_embedding =
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> 'l::field"
  assumes carrier_closed: "division_subring_on E"
    and map_one: "f 1 = 1"
    and map_add_on: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> f (a+b) = f a + f b"
    and map_mult_on: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> f (a*b) = f a * f b"
    and injective_on: "inj_on f E"
begin

lemma E_zero [simp]: "0 \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_one [simp]: "1 \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_neg: "a \<in> E \<Longrightarrow> -a \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_inverse: "a \<in> E \<Longrightarrow> inverse a \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_add: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> a+b \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_mult: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> a*b \<in> E"
  using carrier_closed unfolding division_subring_on_def by blast
lemma E_diff: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> a-b \<in> E"
  unfolding diff_conv_add_uminus by (intro E_add E_neg)
lemma E_divide: "a \<in> E \<Longrightarrow> b \<in> E \<Longrightarrow> a/b \<in> E"
  unfolding divide_inverse by (intro E_mult E_inverse)
lemma E_sum:
  assumes "finite J" "\<And>j. j \<in> J \<Longrightarrow> a j \<in> E"
  shows "(\<Sum>j\<in>J. a j) \<in> E"
  using assms by (induction J rule: finite_induct) (auto intro: E_add)

lemma map_zero [simp]: "f 0 = 0"
proof -
  have "f 0 + 0 = f 0 + f 0" using map_add_on[OF E_zero E_zero] by simp
  then show ?thesis by (simp only: add_left_cancel)
qed
lemma map_eq_zero_on:
  assumes a: "a \<in> E"
  shows "f a = 0 \<longleftrightarrow> a = 0"
proof
  assume "f a = 0"
  then have eq: "f a = f 0" by (simp only: map_zero)
  show "a=0" by (rule inj_onD[OF injective_on eq a E_zero])
next
  assume "a=0"
  then show "f a=0" by (simp only: map_zero)
qed
lemma map_neg_on:
  assumes "a \<in> E"
  shows "f (-a) = - f a"
proof -
  have "f a + f (-a) = 0"
    using map_add_on[OF assms E_neg[OF assms]] by simp
  then show ?thesis by (simp only: add_eq_0_iff)
qed
lemma map_diff_on:
  assumes a: "a \<in> E" and b: "b \<in> E"
  shows "f (a-b) = f a-f b"
  unfolding diff_conv_add_uminus
  by (simp only: map_add_on[OF a E_neg[OF b]] map_neg_on[OF b])
lemma map_inverse_on:
  assumes a: "a \<in> E"
  shows "f (inverse a) = inverse (f a)"
proof (cases "a=0")
  case True then show ?thesis by simp
next
  case False
  have nz: "f a \<noteq> 0" using map_eq_zero_on[OF a] False by simp
  have "f a * f (inverse a) = 1"
    using map_mult_on[OF a E_inverse[OF a]] False map_one by simp
  then show ?thesis by (rule inverse_unique[symmetric])
qed
lemma map_sum_on:
  assumes "finite J" "\<And>j. j \<in> J \<Longrightarrow> a j \<in> E"
  shows "f (\<Sum>j\<in>J. a j) = (\<Sum>j\<in>J. f (a j))"
  using assms by (induction J rule: finite_induct) (auto simp: map_add_on E_sum)

end

section \<open>Shared Coefficient Carrier\<close>

definition rational_generated_carrier :: "'a::field_char_0 set \<Rightarrow> 'a set" where
  "rational_generated_carrier A = division_closure (A \<union> range of_rat)"

lemma rational_generated_carrier_closed:
  "division_subring_on (rational_generated_carrier A)"
  unfolding rational_generated_carrier_def by (rule division_closure_is_division_subring)

lemma rational_generated_carrier_generator:
  "x \<in> A \<Longrightarrow> x \<in> rational_generated_carrier A"
  unfolding rational_generated_carrier_def
  by (rule division_closure_generator) auto

lemma rational_generated_carrier_rationals:
  "range of_rat \<subseteq> rational_generated_carrier A"
  unfolding rational_generated_carrier_def
  by (auto intro: division_closure_generator)

theorem countable_rational_generated_carrier:
  fixes A :: "'a::field_char_0 set"
  assumes "finite A"
  shows "countable (rational_generated_carrier A)"
proof -
  have finite_countable: "countable A" by (rule countable_finite[OF assms])
  have rational_countable: "countable (range (of_rat :: rat \<Rightarrow> 'a::field_char_0))"
    by (intro countable_image countableI_type)
  show ?thesis
    unfolding rational_generated_carrier_def
    by (intro countable_division_closure countable_Un finite_countable rational_countable)
qed

theorem exists_countable_rational_carrier_for_pair:
  assumes P: "P \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q \<in> weyl_algebra"
  shows "\<exists>E c d. division_subring_on E \<and> countable E \<and> range of_rat \<subseteq> E \<and>
    finite {u. c u \<noteq> 0} \<and> finite {u. d u \<noteq> 0} \<and>
    finite_normal_sum {u. c u \<noteq> 0} c = P \<and> finite_normal_sum {u. d u \<noteq> 0} d = Q \<and>
    (\<forall>u\<in>{u. c u \<noteq> 0}. c u \<in> E) \<and> (\<forall>u\<in>{u. d u \<noteq> 0}. d u \<in> E)"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and cP: "finite_normal_sum {u. c u \<noteq> 0} c = P"
    using weyl_exists_finite_coordinates[OF P] by blast
  obtain d where df: "finite {u. d u \<noteq> 0}" and dQ: "finite_normal_sum {u. d u \<noteq> 0} d = Q"
    using weyl_exists_finite_coordinates[OF Q] by blast
  let ?A = "c ` {u. c u \<noteq> 0} \<union> d ` {u. d u \<noteq> 0}"
  let ?E = "rational_generated_carrier ?A"
  have finite_A: "finite ?A" using cf df by simp
  have closed: "division_subring_on ?E" by (rule rational_generated_carrier_closed)
  have count: "countable ?E" by (rule countable_rational_generated_carrier[OF finite_A])
  have rationals: "range of_rat \<subseteq> ?E" by (rule rational_generated_carrier_rationals)
  have c_member: "\<forall>u\<in>{u. c u \<noteq> 0}. c u \<in> ?E"
    by (intro ballI rational_generated_carrier_generator) auto
  have d_member: "\<forall>u\<in>{u. d u \<noteq> 0}. d u \<in> ?E"
    by (intro ballI rational_generated_carrier_generator) auto
  show ?thesis
  proof (rule exI[of _ ?E], rule exI[of _ c], rule exI[of _ d], intro conjI)
    show "division_subring_on ?E" by (rule closed)
  next
    show "countable ?E" by (rule count)
  next
    show "range of_rat \<subseteq> ?E" by (rule rationals)
  next
    show "finite {u. c u \<noteq> 0}" by (rule cf)
  next
    show "finite {u. d u \<noteq> 0}" by (rule df)
  next
    show "finite_normal_sum {u. c u \<noteq> 0} c = P" by (rule cP)
  next
    show "finite_normal_sum {u. d u \<noteq> 0} d = Q" by (rule dQ)
  next
    show "\<forall>u\<in>{u. c u \<noteq> 0}. c u \<in> ?E" by (rule c_member)
  next
    show "\<forall>u\<in>{u. d u \<noteq> 0}. d u \<in> ?E" by (rule d_member)
  qed
qed

theorem exists_countable_pbw_coefficient_carrier:
  assumes P: "P \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q \<in> weyl_algebra"
  shows "\<exists>E. division_subring_on E \<and> countable E \<and> range of_rat \<subseteq> E \<and>
    (\<forall>a b. pbw_coeff P a b \<in> E \<and> pbw_coeff Q a b \<in> E)"
proof -
  obtain E c d where closed: "division_subring_on E" and count: "countable E"
    and rats: "range of_rat \<subseteq> E"
    and cf: "finite {u. c u \<noteq> 0}" and df: "finite {u. d u \<noteq> 0}"
    and cP: "finite_normal_sum {u. c u \<noteq> 0} c = P"
    and dQ: "finite_normal_sum {u. d u \<noteq> 0} d = Q"
    and cm: "\<forall>u\<in>{u. c u \<noteq> 0}. c u \<in> E"
    and dm: "\<forall>u\<in>{u. d u \<noteq> 0}. d u \<in> E"
    using exists_countable_rational_carrier_for_pair[OF P Q] by blast
  have zero: "0 \<in> E" using closed unfolding division_subring_on_def by blast
  have cin: "c u \<in> E" for u
  proof (cases "c u = 0")
    case True then show ?thesis using zero by simp
  next
    case False
    have "u \<in> {u. c u \<noteq> 0}" using False by simp
    then show ?thesis by (rule bspec[OF cm])
  qed
  have din: "d u \<in> E" for u
  proof (cases "d u = 0")
    case True then show ?thesis using zero by simp
  next
    case False
    have "u \<in> {u. d u \<noteq> 0}" using False by simp
    then show ?thesis by (rule bspec[OF dm])
  qed
  have coeffP: "pbw_coeff P a b = c (a,b)" for a b
    using pbw_coeff_finite_coordinates[OF cf, of a b] cP by simp
  have coeffQ: "pbw_coeff Q a b = d (a,b)" for a b
    using pbw_coeff_finite_coordinates[OF df, of a b] dQ by simp
  have all_coefficients: "\<forall>a b. pbw_coeff P a b \<in> E \<and> pbw_coeff Q a b \<in> E"
    by (simp add: coeffP coeffQ cin din)
  show ?thesis
    by (rule exI[of _ E]) (simp only: closed count rats all_coefficients simp_thms)
qed

section \<open>Carrier Linear Systems\<close>

lemma finite_row_elimination:
  fixes A :: "'r \<Rightarrow> 'j \<Rightarrow> 'a::field"
  shows "(\<Sum>j\<in>J. (d*A r j - a*A p j)*x j) =
    d*(\<Sum>j\<in>J. A r j*x j) - a*(\<Sum>j\<in>J. A p j*x j)"
  by (simp add: algebra_simps sum_subtractf sum_distrib_left)

lemma pivot_elimination_identity:
  fixes d a t R P b c :: "'a::field"
  assumes "a*t+R=b" "d*t+P=c"
  shows "d*R-a*P=d*b-a*c"
  unfolding assms[symmetric] by (simp add: algebra_simps)

lemma pivot_recovery_identity:
  fixes d a R P b c :: "'a::field"
  assumes "d \<noteq> 0" "d*R-a*P=d*b-a*c"
  shows "a*((c-P)/d)+R=b"
proof -
  have "d*(a*((c-P)/d)+R) = a*c-a*P+d*R"
    using assms(1) by (simp add: field_simps algebra_simps)
  also have "... = (d*R-a*P)+a*c" by (simp add: algebra_simps)
  also have "... = d*b" by (simp only: assms(2)) simp
  finally show ?thesis using assms(1) by simp
qed

context dixmier_carrier_field_embedding
begin

text \<open>Only the unknown set is finite. The row set, the ambient fields and
all values outside the indexed coefficient region are unrestricted.\<close>

theorem carrier_finite_system_solution:
  fixes I :: "'r set" and J :: "'j set"
    and A :: "'r \<Rightarrow> 'j \<Rightarrow> 'k"
    and b :: "'r \<Rightarrow> 'k" and x :: "'j \<Rightarrow> 'l"
  assumes fin: "finite J"
    and coeff: "\<And>r j. r \<in> I \<Longrightarrow> j \<in> J \<Longrightarrow> A r j \<in> E"
    and rhs: "\<And>r. r \<in> I \<Longrightarrow> b r \<in> E"
    and sol: "\<And>r. r \<in> I \<Longrightarrow> (\<Sum>j\<in>J. f (A r j)*x j) = f (b r)"
  shows "\<exists>y::'j \<Rightarrow> 'k. (\<forall>j. y j \<in> E) \<and>
    (\<forall>r\<in>I. (\<Sum>j\<in>J. A r j*y j) = b r)"
  using fin coeff rhs sol
proof (induction J arbitrary: A b x rule: finite_induct)
  case empty
  have bz: "b r = 0" if "r \<in> I" for r
    using empty.prems(2)[OF that] empty.prems(3)[OF that]
      map_eq_zero_on by simp
  show ?case
    by (rule exI[of _ "\<lambda>j. 0"]) (simp add: bz)
next
  case (insert k J)
  have ae: "A r j \<in> E" if "r \<in> I" "j \<in> insert k J" for r j
    by (rule insert.prems(1)[OF that])
  have be: "b r \<in> E" if "r \<in> I" for r
    by (rule insert.prems(2)[OF that])
  have row: "f (A r k)*x k + (\<Sum>j\<in>J. f (A r j)*x j) = f (b r)"
    if "r \<in> I" for r
    using insert.prems(3)[OF that] insert.hyps by simp
  show ?case
  proof (cases "\<forall>r\<in>I. A r k = 0")
    case True
    have tail: "(\<Sum>j\<in>J. f (A r j)*x j) = f (b r)" if "r \<in> I" for r
      using row[OF that] True that by simp
    obtain y :: "'j \<Rightarrow> 'k" where ye: "\<forall>j. y j \<in> E"
      and ys: "\<forall>r\<in>I. (\<Sum>j\<in>J. A r j*y j) = b r"
      using insert.IH[of A b x] ae be tail by blast
    show ?thesis
      by (rule exI[of _ y]) (use ye ys True insert.hyps in auto)
  next
    case False
    then obtain p where pi: "p \<in> I" and nz: "A p k \<noteq> 0" by blast
    let ?d = "A p k"
    let ?B = "\<lambda>r j. ?d*A r j - A r k*A p j"
    let ?c = "\<lambda>r. ?d*b r - A r k*b p"
    have de: "?d \<in> E" by (rule ae[OF pi]) simp
    have ake: "A r k \<in> E" if "r \<in> I" for r
      by (rule ae[OF that]) simp
    have aje: "A r j \<in> E" if "r \<in> I" "j \<in> J" for r j
      by (rule ae[OF that(1)]) (simp add: that(2))
    have Be: "?B r j \<in> E" if "r \<in> I" "j \<in> J" for r j
      by (intro E_diff E_mult de ake[OF that(1)] aje[OF that] aje[OF pi that(2)])
    have ce: "?c r \<in> E" if "r \<in> I" for r
      by (intro E_diff E_mult de ake[OF that] be[OF that] be[OF pi])
    have mapped_B: "f (?B r j) = f ?d*f (A r j) - f (A r k)*f (A p j)"
      if "r \<in> I" "j \<in> J" for r j
      by (simp only: map_diff_on[OF E_mult[OF de aje[OF that]] E_mult[OF ake[OF that(1)] aje[OF pi that(2)]]]
          map_mult_on[OF de aje[OF that]] map_mult_on[OF ake[OF that(1)] aje[OF pi that(2)]])
    have mapped_c: "f (?c r) = f ?d*f (b r) - f (A r k)*f (b p)"
      if "r \<in> I" for r
      by (simp only: map_diff_on[OF E_mult[OF de be[OF that]] E_mult[OF ake[OF that] be[OF pi]]]
          map_mult_on[OF de be[OF that]] map_mult_on[OF ake[OF that] be[OF pi]])
    have reduced: "(\<Sum>j\<in>J. f (?B r j)*x j) = f (?c r)"
      if ri: "r \<in> I" for r
    proof -
      have "(\<Sum>j\<in>J. f (?B r j)*x j) =
        (\<Sum>j\<in>J. (f ?d*f (A r j) - f (A r k)*f (A p j))*x j)"
        by (rule sum.cong[OF refl]) (simp only: mapped_B[OF ri])
      also have "... = f ?d*(\<Sum>j\<in>J. f (A r j)*x j) -
        f (A r k)*(\<Sum>j\<in>J. f (A p j)*x j)"
        by (rule finite_row_elimination)
      also have "... = f ?d*f (b r) - f (A r k)*f (b p)"
        by (rule pivot_elimination_identity[OF row[OF ri] row[OF pi]])
      also have "... = f (?c r)" by (rule mapped_c[OF ri, symmetric])
      finally show ?thesis .
    qed
    obtain y :: "'j \<Rightarrow> 'k" where ye: "\<forall>j. y j \<in> E"
      and ys: "\<forall>r\<in>I. (\<Sum>j\<in>J. ?B r j*y j) = ?c r"
    proof -
      have ex: "\<exists>y::'j \<Rightarrow> 'k. (\<forall>j. y j \<in> E) \<and>
        (\<forall>r\<in>I. (\<Sum>j\<in>J. ?B r j*y j) = ?c r)"
      proof (rule insert.IH[where x=x])
        show "\<And>r j. r \<in> I \<Longrightarrow> j \<in> J \<Longrightarrow> ?B r j \<in> E" by (rule Be)
        show "\<And>r. r \<in> I \<Longrightarrow> ?c r \<in> E" by (rule ce)
        show "\<And>r. r \<in> I \<Longrightarrow> (\<Sum>j\<in>J. f (?B r j)*x j) = f (?c r)" by (rule reduced)
      qed
      show thesis using ex that by blast
    qed
    let ?P = "\<Sum>j\<in>J. A p j*y j"
    let ?z = "(b p - ?P)/?d"
    have Pe: "?P \<in> E"
      by (rule E_sum[OF insert.hyps(1)]) (intro E_mult aje[OF pi] ye[rule_format])
    have ze: "?z \<in> E" by (intro E_divide E_diff be[OF pi] Pe de)
    have recovered: "A r k*?z + (\<Sum>j\<in>J. A r j*y j) = b r"
      if ri: "r \<in> I" for r
    proof -
      have "?d*(\<Sum>j\<in>J. A r j*y j) - A r k*?P = ?d*b r-A r k*b p"
        using ys[rule_format, OF ri] by (simp only: finite_row_elimination)
      then show ?thesis by (rule pivot_recovery_identity[OF nz])
    qed
    show ?thesis
    proof (rule exI[of _ "y(k := ?z)"], intro conjI)
      show "\<forall>j. (y(k := ?z)) j \<in> E" using ye ze by simp
      show "\<forall>r\<in>I. (\<Sum>j\<in>insert k J. A r j*(y(k := ?z)) j) = b r"
      proof (intro ballI)
        fix r assume ri: "r \<in> I"
        have tail: "(\<Sum>j\<in>J. A r j*(y(k := ?z)) j) = (\<Sum>j\<in>J. A r j*y j)"
        proof (rule sum.cong[OF refl])
          fix j assume ji: "j \<in> J"
          have "j \<noteq> k" using ji insert.hyps(2) by blast
          then show "A r j*(y(k := ?z)) j = A r j*y j" by simp
        qed
        show "(\<Sum>j\<in>insert k J. A r j*(y(k := ?z)) j) = b r"
          by (simp only: sum.insert[OF insert.hyps] fun_upd_same tail recovered[OF ri])
      qed
    qed
  qed
qed

corollary carrier_finite_system_descends:
  assumes "finite J"
    "\<And>r j. r \<in> I \<Longrightarrow> j \<in> J \<Longrightarrow> A r j \<in> E"
    "\<And>r. r \<in> I \<Longrightarrow> b r \<in> E"
    "\<exists>x. \<forall>r\<in>I. (\<Sum>j\<in>J. f (A r j)*x j) = f (b r)"
  shows "\<exists>y. (\<forall>j. y j \<in> E) \<and> (\<forall>r\<in>I. (\<Sum>j\<in>J. A r j*y j) = b r)"
  using assms carrier_finite_system_solution by blast

end

section \<open>Carrier PBW Recovery\<close>

locale dixmier_carrier_char_zero_embedding = dixmier_carrier_field_embedding E f
  for E :: "'k::field_char_0 set" and f :: "'k \<Rightarrow> 'l::field"
begin

lemma E_of_nat: "of_nat n \<in> E"
  by (induction n) (simp_all add: of_nat_Suc E_add)

lemma map_of_nat [simp]: "f (of_nat n) = of_nat n"
  by (induction n) (simp_all add: of_nat_Suc map_add_on E_of_nat map_one)

lemma target_of_nat_eq_zero:
  "(of_nat n :: 'l) = 0 \<longleftrightarrow> n = 0"
proof
  assume h: "(of_nat n :: 'l) = 0"
  have "f (of_nat n) = 0" by (simp only: map_of_nat h)
  then have "(of_nat n :: 'k) = 0" using map_eq_zero_on[OF E_of_nat, of n] by blast
  then show "n = 0" by simp
next
  assume "n=0" then show "(of_nat n :: 'l)=0" by simp
qed

lemma target_factorial_nonzero:
  "of_nat (fact j) \<noteq> (0 :: 'l)"
  by (simp add: target_of_nat_eq_zero)

lemma target_coeff_poly_normal_monomial:
  "coeff_poly (normal_monomial a b :: 'l poly_operator) j =
    (if j = b then [:0, 1:] ^ a else 0)"
  by (rule coeff_poly_normal_monomial_factorial_nonzero[OF target_factorial_nonzero])

lemma target_pbw_coeff_normal_monomial:
  "pbw_coeff (normal_monomial a b :: 'l poly_operator) u v =
    (if u = a \<and> v = b then 1 else 0)"
  by (simp add: pbw_coeff_def target_coeff_poly_normal_monomial coeff_X_power_local)

lemma target_pbw_coeff_finite_normal_sum:
  assumes "finite S"
  shows "pbw_coeff (finite_normal_sum S c :: 'l poly_operator) a b =
    (if (a,b) \<in> S then c (a,b) else 0)"
  using assms
proof (induction S)
  case empty show ?case by (simp add: pbw_coeff_def zero_fun_def[symmetric])
next
  case (insert u S)
  show ?case
    unfolding finite_normal_sum_insert[OF insert.hyps]
    by (simp only: pbw_coeff_add pbw_coeff_smult target_pbw_coeff_normal_monomial insert.IH;
      use insert.hyps in \<open>auto simp: prod_eq_iff split: if_splits\<close>)
qed

lemma target_pbw_coeff_finite_coordinates:
  assumes "finite {u. c u \<noteq> 0}"
  shows "pbw_coeff (finite_normal_sum {u. c u \<noteq> 0} c :: 'l poly_operator) a b = c (a,b)"
  by (simp add: target_pbw_coeff_finite_normal_sum[OF assms])

lemma target_weyl_pbw_injective:
  assumes "T \<in> (weyl_algebra :: 'l poly_operator set)" "U \<in> weyl_algebra"
    "\<And>a b. pbw_coeff T a b = pbw_coeff U a b"
  shows "T = U"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and cT: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF assms(1)] by blast
  obtain d where df: "finite {u. d u \<noteq> 0}" and dU: "finite_normal_sum {u. d u \<noteq> 0} d = U"
    using weyl_exists_finite_coordinates[OF assms(2)] by blast
  have cd: "c = d"
  proof (rule ext)
    fix u
    have "c u = pbw_coeff T (fst u) (snd u)"
      using target_pbw_coeff_finite_coordinates[OF cf, of "fst u" "snd u"] cT by simp
    also have "\<dots> = pbw_coeff U (fst u) (snd u)" by (rule assms(3))
    also have "\<dots> = d u"
      using target_pbw_coeff_finite_coordinates[OF df, of "fst u" "snd u"] dU by simp
    finally show "c u = d u" .
  qed
  show ?thesis using cT dU cd by simp
qed

end

section \<open>Carrier PBW Transport\<close>

definition carrier_weyl :: "'a::field set \<Rightarrow> 'a poly_operator set" where
  "carrier_weyl E = {T. T \<in> weyl_algebra \<and> (\<forall>a b. pbw_coeff T a b \<in> E)}"

lemma carrier_weyl_in_weyl:
  "T \<in> carrier_weyl E \<Longrightarrow> T \<in> weyl_algebra"
  unfolding carrier_weyl_def by simp
lemma carrier_weyl_coeff:
  "T \<in> carrier_weyl E \<Longrightarrow> pbw_coeff T a b \<in> E"
  unfolding carrier_weyl_def by simp

context dixmier_carrier_char_zero_embedding
begin

lemma carrier_weyl_zero: "0 \<in> carrier_weyl E"
  unfolding carrier_weyl_def by (simp add: weyl_algebra_def pbw_coeff_def op_adjoin_zero)
lemma carrier_weyl_add:
  assumes "T \<in> carrier_weyl E" "U \<in> carrier_weyl E"
  shows "T+U \<in> carrier_weyl E"
  using assms unfolding carrier_weyl_def
  by (auto intro: bc_weyl_add E_add simp: pbw_coeff_add)
lemma carrier_weyl_diff:
  assumes "T \<in> carrier_weyl E" "U \<in> carrier_weyl E"
  shows "T-U \<in> carrier_weyl E"
  using assms unfolding carrier_weyl_def
  by (auto intro: bc_weyl_diff E_diff simp: bc_pbw_coeff_diff)
lemma carrier_weyl_smult:
  assumes "T \<in> carrier_weyl E" "c \<in> E"
  shows "(\<lambda>p. smult c (T p)) \<in> carrier_weyl E"
  using assms unfolding carrier_weyl_def
  by (auto intro: bc_weyl_smult E_mult simp: pbw_coeff_smult)
lemma carrier_weyl_sum:
  assumes "finite J" "\<And>j. j \<in> J \<Longrightarrow> T j \<in> carrier_weyl E"
  shows "(\<Sum>j\<in>J. T j) \<in> carrier_weyl E"
  using assms by (induction J rule: finite_induct) (auto intro: carrier_weyl_zero carrier_weyl_add)
lemma carrier_weyl_normal_monomial:
  "normal_monomial a b \<in> carrier_weyl E"
  unfolding carrier_weyl_def
  by (simp add: normal_monomial_in_weyl pbw_coeff_normal_monomial)
lemma carrier_weyl_finite_normal_sum:
  assumes "finite J" "\<And>j. j \<in> J \<Longrightarrow> c j \<in> E"
  shows "finite_normal_sum J c \<in> carrier_weyl E"
  unfolding carrier_weyl_def
  using assms finite_normal_sum_in_weyl[OF assms(1)]
    pbw_coeff_finite_normal_sum[OF assms(1), of c] by auto

text \<open>Coefficient naturality needs no homomorphism laws outside E:
the finite normal form is coefficientwise, and zero is preserved.\<close>
lemma carrier_base_change_in_weyl:
  assumes "T \<in> weyl_algebra"
  shows "concrete_base_change f T \<in> weyl_algebra"
  unfolding concrete_base_change_def
  by (rule finite_normal_sum_in_weyl[OF weyl_pbw_finite_support[OF assms]])
lemma carrier_base_change_coeff:
  assumes "T \<in> weyl_algebra"
  shows "pbw_coeff (concrete_base_change f T) a b = f (pbw_coeff T a b)"
  unfolding concrete_base_change_def
  by (cases "pbw_coeff T a b = 0")
     (simp_all add: target_pbw_coeff_finite_normal_sum[OF weyl_pbw_finite_support[OF assms]])
lemma carrier_base_change_finite_normal_sum:
  assumes "finite S"
  shows "concrete_base_change f (finite_normal_sum S c) = finite_normal_sum S (f \<circ> c)"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change f (finite_normal_sum S c) \<in> weyl_algebra"
    by (intro carrier_base_change_in_weyl finite_normal_sum_in_weyl assms)
  show "finite_normal_sum S (f \<circ> c) \<in> weyl_algebra"
    by (rule finite_normal_sum_in_weyl[OF assms])
  fix a b
  show "pbw_coeff (concrete_base_change f (finite_normal_sum S c)) a b =
      pbw_coeff (finite_normal_sum S (f \<circ> c)) a b"
    by (simp add: carrier_base_change_coeff[OF finite_normal_sum_in_weyl[OF assms]]
        pbw_coeff_finite_normal_sum[OF assms] target_pbw_coeff_finite_normal_sum[OF assms])
qed
lemma carrier_base_change_support:
  assumes "T \<in> carrier_weyl E"
  shows "{u. pbw_coeff (concrete_base_change f T) (fst u) (snd u) \<noteq> 0} =
    {u. pbw_coeff T (fst u) (snd u) \<noteq> 0}"
  by (simp add: carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF assms]]
      map_eq_zero_on[OF carrier_weyl_coeff[OF assms]])
lemma carrier_base_change_injective:
  assumes "T \<in> carrier_weyl E" "U \<in> carrier_weyl E"
    "concrete_base_change f T = concrete_base_change f U"
  shows "T=U"
proof (rule weyl_pbw_injective[OF carrier_weyl_in_weyl[OF assms(1)] carrier_weyl_in_weyl[OF assms(2)]])
  fix a b
  have "f (pbw_coeff T a b) = f (pbw_coeff U a b)"
    using arg_cong[OF assms(3), of "\<lambda>V. pbw_coeff V a b"]
    by (simp only: carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF assms(1)]]
        carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF assms(2)]])
  then show "pbw_coeff T a b = pbw_coeff U a b"
    by (rule inj_onD[OF injective_on _ carrier_weyl_coeff[OF assms(1)] carrier_weyl_coeff[OF assms(2)]])
qed

lemma carrier_base_change_add:
  assumes T: "T \<in> carrier_weyl E" and U: "U \<in> carrier_weyl E"
  shows "concrete_base_change f (T+U) = concrete_base_change f T + concrete_base_change f U"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change f (T+U) \<in> weyl_algebra"
    by (intro carrier_base_change_in_weyl bc_weyl_add carrier_weyl_in_weyl[OF T]
        carrier_weyl_in_weyl[OF U])
  show "concrete_base_change f T + concrete_base_change f U \<in> weyl_algebra"
    by (intro bc_weyl_add carrier_base_change_in_weyl carrier_weyl_in_weyl[OF T]
        carrier_weyl_in_weyl[OF U])
  fix a b
  show "pbw_coeff (concrete_base_change f (T+U)) a b =
      pbw_coeff (concrete_base_change f T + concrete_base_change f U) a b"
    by (simp only: carrier_base_change_coeff[OF bc_weyl_add[OF carrier_weyl_in_weyl[OF T] carrier_weyl_in_weyl[OF U]]]
        pbw_coeff_add carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF T]]
        carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF U]]
        map_add_on[OF carrier_weyl_coeff[OF T] carrier_weyl_coeff[OF U]])
qed
lemma carrier_base_change_smult:
  assumes T: "T \<in> carrier_weyl E" and c: "c \<in> E"
  shows "concrete_base_change f (\<lambda>p. smult c (T p)) =
    (\<lambda>p. smult (f c) (concrete_base_change f T p))"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change f (\<lambda>p. smult c (T p)) \<in> weyl_algebra"
    by (intro carrier_base_change_in_weyl bc_weyl_smult carrier_weyl_in_weyl[OF T])
  show "(\<lambda>p. smult (f c) (concrete_base_change f T p)) \<in> weyl_algebra"
    by (intro bc_weyl_smult carrier_base_change_in_weyl carrier_weyl_in_weyl[OF T])
  fix a b
  show "pbw_coeff (concrete_base_change f (\<lambda>p. smult c (T p))) a b =
    pbw_coeff (\<lambda>p. smult (f c) (concrete_base_change f T p)) a b"
    by (simp only: carrier_base_change_coeff[OF bc_weyl_smult[OF carrier_weyl_in_weyl[OF T]]]
        pbw_coeff_smult carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF T]]
        map_mult_on[OF c carrier_weyl_coeff[OF T]])
qed

end

section \<open>Carrier Weyl Span Descent\<close>

context dixmier_carrier_char_zero_embedding
begin

theorem carrier_finite_weyl_span_descends:
  fixes J :: "'j set" and v :: "'j \<Rightarrow> 'k poly_operator" and T :: "'k poly_operator"
  assumes finite_J: "finite J"
    and vectors: "\<And>j. j \<in> J \<Longrightarrow> v j \<in> carrier_weyl E"
    and target: "T \<in> carrier_weyl E"
    and solution: "\<exists>x :: 'j \<Rightarrow> 'l.
      (\<Sum>j\<in>J. (\<lambda>p. smult (x j) (concrete_base_change f (v j) p))) = concrete_base_change f T"
  shows "\<exists>y :: 'j \<Rightarrow> 'k. (\<forall>j. y j \<in> E) \<and>
    (\<Sum>j\<in>J. (\<lambda>p. smult (y j) (v j p))) = T"
proof -
  obtain x where equality:
    "(\<Sum>j\<in>J. (\<lambda>p. smult (x j) (concrete_base_change f (v j) p))) = concrete_base_change f T"
    using solution by blast
  have vw: "v j \<in> weyl_algebra" if "j \<in> J" for j
    by (rule carrier_weyl_in_weyl[OF vectors[OF that]])
  have tw: "T \<in> weyl_algebra" by (rule carrier_weyl_in_weyl[OF target])
  let ?A = "\<lambda>u j. pbw_coeff (v j) (fst u) (snd u)"
  let ?b = "\<lambda>u. pbw_coeff T (fst u) (snd u)"
  have coordinates: "(\<Sum>j\<in>J. f (?A u j)*x j) = f (?b u)" for u
    using arg_cong[OF equality, of "\<lambda>V. pbw_coeff V (fst u) (snd u)"]
    by (simp add: bc_pbw_coeff_sum pbw_coeff_smult
        carrier_base_change_coeff[OF vw] carrier_base_change_coeff[OF tw] mult.commute)
  have ex: "\<exists>y::'j \<Rightarrow> 'k. (\<forall>j. y j \<in> E) \<and>
    (\<forall>u\<in>(UNIV::(nat\<times>nat) set). (\<Sum>j\<in>J. ?A u j*y j) = ?b u)"
  proof (rule carrier_finite_system_solution[OF finite_J, where x=x])
    show "\<And>u j. u \<in> (UNIV::(nat\<times>nat) set) \<Longrightarrow> j \<in> J \<Longrightarrow> ?A u j \<in> E"
      by (intro carrier_weyl_coeff vectors)
    show "\<And>u. u \<in> (UNIV::(nat\<times>nat) set) \<Longrightarrow> ?b u \<in> E"
      by (rule carrier_weyl_coeff[OF target])
    show "\<And>u. u \<in> (UNIV::(nat\<times>nat) set) \<Longrightarrow>
      (\<Sum>j\<in>J. f (?A u j)*x j) = f (?b u)" by (rule coordinates)
  qed
  then obtain y where ye: "\<forall>j. y j \<in> E"
    and ys: "\<forall>u\<in>(UNIV::(nat\<times>nat) set). (\<Sum>j\<in>J. ?A u j*y j) = ?b u" by blast
  let ?S = "\<Sum>j\<in>J. (\<lambda>p. smult (y j) (v j p))"
  have sw: "?S \<in> weyl_algebra" by (intro bc_weyl_sum bc_weyl_smult vw)
  have st: "?S=T"
  proof (rule weyl_pbw_injective[OF sw tw])
    fix a b
    have "(\<Sum>j\<in>J. pbw_coeff (v j) a b*y j) = pbw_coeff T a b"
      using ys[rule_format, of "(a,b)"] by simp
    then show "pbw_coeff ?S a b = pbw_coeff T a b"
      by (simp add: bc_pbw_coeff_sum pbw_coeff_smult mult.commute)
  qed
  show ?thesis by (rule exI[of _ y]) (simp only: ye st simp_thms)
qed

end

section \<open>Carrier Operator Products\<close>

context dixmier_carrier_char_zero_embedding
begin

lemma carrier_base_change_zero [simp]: "concrete_base_change f 0 = 0"
  using carrier_base_change_finite_normal_sum[OF finite.emptyI, of "\<lambda>_. 0"] by simp
lemma carrier_base_change_normal_monomial:
  "concrete_base_change f (normal_monomial a b) = normal_monomial a b"
  using carrier_base_change_finite_normal_sum[of "{(a,b)}" "\<lambda>_. 1"]
  by (simp add: finite_normal_sum_def map_one)
lemma carrier_base_change_id [simp]: "concrete_base_change f id = id"
  using carrier_base_change_normal_monomial[of 0 0] by simp
lemma carrier_base_change_x [simp]: "concrete_base_change f x_op = x_op"
  using carrier_base_change_normal_monomial[of 1 0] by (simp add: normal_monomial_def)
lemma carrier_base_change_y [simp]: "concrete_base_change f y_op = y_op"
  using carrier_base_change_normal_monomial[of 0 1] by (simp add: normal_monomial_def)
lemma carrier_weyl_id: "id \<in> carrier_weyl E"
  using carrier_weyl_normal_monomial[of 0 0] by simp
lemma carrier_weyl_x: "x_op \<in> carrier_weyl E"
  using carrier_weyl_normal_monomial[of 1 0] by (simp add: normal_monomial_def)
lemma carrier_weyl_y: "y_op \<in> carrier_weyl E"
  using carrier_weyl_normal_monomial[of 0 1] by (simp add: normal_monomial_def)

lemma carrier_base_change_sum:
  assumes "finite J" "\<And>j. j \<in> J \<Longrightarrow> T j \<in> carrier_weyl E"
  shows "concrete_base_change f (\<Sum>j\<in>J. T j) = (\<Sum>j\<in>J. concrete_base_change f (T j))"
  using assms
proof (induction J rule: finite_induct)
  case empty then show ?case by (simp only: sum.empty carrier_base_change_zero)
next
  case (insert j J)
  have tj: "T j \<in> carrier_weyl E" by (rule insert.prems) simp
  have tail: "\<And>k. k \<in> J \<Longrightarrow> T k \<in> carrier_weyl E" by (rule insert.prems) simp
  have ts: "(\<Sum>k\<in>J. T k) \<in> carrier_weyl E" by (rule carrier_weyl_sum[OF insert.hyps(1) tail])
  show ?case
    by (simp only: sum.insert[OF insert.hyps] carrier_base_change_add[OF tj ts] insert.IH[OF tail])
qed

lemma carrier_base_change_diff:
  assumes T: "T \<in> carrier_weyl E" and U: "U \<in> carrier_weyl E"
  shows "concrete_base_change f (T-U) = concrete_base_change f T - concrete_base_change f U"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change f (T-U) \<in> weyl_algebra"
    by (intro carrier_base_change_in_weyl bc_weyl_diff carrier_weyl_in_weyl[OF T]
        carrier_weyl_in_weyl[OF U])
  show "concrete_base_change f T - concrete_base_change f U \<in> weyl_algebra"
    by (intro bc_weyl_diff carrier_base_change_in_weyl carrier_weyl_in_weyl[OF T]
        carrier_weyl_in_weyl[OF U])
  fix a b
  show "pbw_coeff (concrete_base_change f (T-U)) a b =
      pbw_coeff (concrete_base_change f T - concrete_base_change f U) a b"
    by (simp only: carrier_base_change_coeff[OF bc_weyl_diff[OF carrier_weyl_in_weyl[OF T] carrier_weyl_in_weyl[OF U]]]
        bc_pbw_coeff_diff carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF T]]
        carrier_base_change_coeff[OF carrier_weyl_in_weyl[OF U]]
        map_diff_on[OF carrier_weyl_coeff[OF T] carrier_weyl_coeff[OF U]])
qed

lemma carrier_normal_terms:
  assumes fin: "finite J" and ce: "\<And>j. j \<in> J \<Longrightarrow> c j \<in> E"
  shows "(\<Sum>j\<in>J. (\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p))) \<in> carrier_weyl E"
  by (intro carrier_weyl_sum[OF fin] carrier_weyl_smult carrier_weyl_normal_monomial ce)
lemma carrier_base_change_normal_terms:
  assumes fin: "finite J" and ce: "\<And>j. j \<in> J \<Longrightarrow> c j \<in> E"
  shows "concrete_base_change f (\<Sum>j\<in>J. (\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p))) =
    (\<Sum>j\<in>J. (\<lambda>p. smult (f (c j)) (normal_monomial (a j) (b j) p)))"
proof -
  have terms: "(\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p)) \<in> carrier_weyl E"
    if "j \<in> J" for j by (intro carrier_weyl_smult carrier_weyl_normal_monomial ce[OF that])
  have mapped: "concrete_base_change f (\<Sum>j\<in>J. (\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p))) =
    (\<Sum>j\<in>J. concrete_base_change f (\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p)))"
    by (rule carrier_base_change_sum[OF fin terms])
  show ?thesis unfolding mapped
  proof (rule sum.cong[OF refl])
    fix j assume ji: "j \<in> J"
    show "concrete_base_change f (\<lambda>p. smult (c j) (normal_monomial (a j) (b j) p)) =
      (\<lambda>p. smult (f (c j)) (normal_monomial (a j) (b j) p))"
      by (simp only: carrier_base_change_smult[OF carrier_weyl_normal_monomial ce[OF ji]]
          carrier_base_change_normal_monomial)
  qed
qed

lemma carrier_finite_normal_product:
  assumes sf: "finite S" and tf: "finite T"
    and ce: "\<And>u. u \<in> S \<Longrightarrow> c u \<in> E"
    and de: "\<And>v. v \<in> T \<Longrightarrow> d v \<in> E"
  shows "op_comp (finite_normal_sum S c) (finite_normal_sum T d) \<in> carrier_weyl E"
  unfolding finite_normal_sum_mul[OF sf tf]
  by (intro carrier_weyl_sum[OF sf] carrier_weyl_sum[OF tf] carrier_normal_terms finite_atMost
      E_mult E_of_nat ce de)

lemma carrier_base_change_finite_product:
  assumes sf: "finite S" and tf: "finite T"
    and ce: "\<And>u. u \<in> S \<Longrightarrow> c u \<in> E"
    and de: "\<And>v. v \<in> T \<Longrightarrow> d v \<in> E"
  shows "concrete_base_change f (op_comp (finite_normal_sum S c) (finite_normal_sum T d)) =
    op_comp (finite_normal_sum S (f \<circ> c)) (finite_normal_sum T (f \<circ> d))"
proof -
  let ?C = "\<lambda>u v k. c u*d v*of_nat ((snd u choose k)*nat_desc_factorial (fst v) k)"
  let ?N = "\<lambda>u v k. normal_monomial (fst u+fst v-k) (snd u+snd v-k)"
  let ?J = "\<lambda>u v. {..min (fst v) (snd u)}"
  have coeff: "?C u v k \<in> E" if "u \<in> S" "v \<in> T" for u v k
    by (intro E_mult ce[OF that(1)] de[OF that(2)] E_of_nat)
  have inner: "(\<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) \<in> carrier_weyl E"
    if "u \<in> S" "v \<in> T" for u v
    by (intro carrier_normal_terms finite_atMost coeff[OF that])
  have middle: "(\<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) \<in> carrier_weyl E"
    if "u \<in> S" for u
    by (intro carrier_weyl_sum[OF tf] inner[OF that])
  have outer_map: "concrete_base_change f
      (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) =
      (\<Sum>u\<in>S. concrete_base_change f (\<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))))"
    by (rule carrier_base_change_sum[OF sf middle])
  have mapping: "concrete_base_change f
      (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) =
      (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (f (?C u v k)) (?N u v k p)))"
  proof (rule trans[OF outer_map], rule sum.cong[OF refl])
    fix u assume us: "u \<in> S"
    have inner_map: "concrete_base_change f
        (\<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) =
        (\<Sum>v\<in>T. concrete_base_change f (\<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))))"
      by (rule carrier_base_change_sum[OF tf inner[OF us]])
    show "concrete_base_change f
        (\<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) =
        (\<Sum>v\<in>T. \<Sum>k\<in>?J u v. (\<lambda>p. smult (f (?C u v k)) (?N u v k p)))"
    proof (rule trans[OF inner_map], rule sum.cong[OF refl])
      fix v assume vt: "v \<in> T"
      show "concrete_base_change f (\<Sum>k\<in>?J u v. (\<lambda>p. smult (?C u v k) (?N u v k p))) =
        (\<Sum>k\<in>?J u v. (\<lambda>p. smult (f (?C u v k)) (?N u v k p)))"
        by (rule carrier_base_change_normal_terms[OF finite_atMost]) (rule coeff[OF us vt])
    qed
  qed
  have mapped_coeff:
    "f (?C u v k) = f (c u)*f (d v)*of_nat ((snd u choose k)*nat_desc_factorial (fst v) k)"
    if "u \<in> S" "v \<in> T" for u v k
    by (simp only: map_mult_on[OF E_mult[OF ce[OF that(1)] de[OF that(2)]] E_of_nat]
        map_mult_on[OF ce[OF that(1)] de[OF that(2)]] map_of_nat)
  show ?thesis
    unfolding finite_normal_sum_mul[OF sf tf] mapping comp_apply
    by (intro sum.cong refl) (simp only: mapped_coeff)
qed

lemma carrier_weyl_finite_coordinates:
  assumes T: "T \<in> carrier_weyl E"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> (\<forall>u. c u \<in> E) \<and>
    finite_normal_sum {u. c u \<noteq> 0} c = T"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and ct: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF carrier_weyl_in_weyl[OF T]] by blast
  have ce: "c u \<in> E" for u
  proof -
    have "c u = pbw_coeff T (fst u) (snd u)"
      using pbw_coeff_finite_coordinates[OF cf, of "fst u" "snd u"] ct by simp
    then show ?thesis using carrier_weyl_coeff[OF T, of "fst u" "snd u"] by simp
  qed
  show ?thesis by (rule exI[of _ c]) (simp only: cf ct ce simp_thms)
qed

lemma carrier_weyl_comp:
  assumes T: "T \<in> carrier_weyl E" and U: "U \<in> carrier_weyl E"
  shows "op_comp T U \<in> carrier_weyl E"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and ce: "\<forall>u. c u \<in> E"
    and ct: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using carrier_weyl_finite_coordinates[OF T] by blast
  obtain d where df: "finite {u. d u \<noteq> 0}" and de: "\<forall>u. d u \<in> E"
    and du: "finite_normal_sum {u. d u \<noteq> 0} d = U"
    using carrier_weyl_finite_coordinates[OF U] by blast
  have "op_comp (finite_normal_sum {u. c u \<noteq> 0} c) (finite_normal_sum {u. d u \<noteq> 0} d) \<in> carrier_weyl E"
    by (rule carrier_finite_normal_product[OF cf df]) (intro ce[rule_format] de[rule_format])+
  then show ?thesis by (simp only: ct du)
qed
lemma carrier_base_change_comp:
  assumes T: "T \<in> carrier_weyl E" and U: "U \<in> carrier_weyl E"
  shows "concrete_base_change f (op_comp T U) = op_comp (concrete_base_change f T) (concrete_base_change f U)"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and ce: "\<forall>u. c u \<in> E"
    and ct: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using carrier_weyl_finite_coordinates[OF T] by blast
  obtain d where df: "finite {u. d u \<noteq> 0}" and de: "\<forall>u. d u \<in> E"
    and du: "finite_normal_sum {u. d u \<noteq> 0} d = U"
    using carrier_weyl_finite_coordinates[OF U] by blast
  have cm: "concrete_base_change f T = finite_normal_sum {u. c u \<noteq> 0} (f \<circ> c)"
    using carrier_base_change_finite_normal_sum[OF cf, of c] ct by simp
  have dm: "concrete_base_change f U = finite_normal_sum {u. d u \<noteq> 0} (f \<circ> d)"
    using carrier_base_change_finite_normal_sum[OF df, of d] du by simp
  have "concrete_base_change f (op_comp (finite_normal_sum {u. c u \<noteq> 0} c)
      (finite_normal_sum {u. d u \<noteq> 0} d)) =
    op_comp (finite_normal_sum {u. c u \<noteq> 0} (f \<circ> c)) (finite_normal_sum {u. d u \<noteq> 0} (f \<circ> d))"
    by (rule carrier_base_change_finite_product[OF cf df]) (intro ce[rule_format] de[rule_format])+
  then show ?thesis by (simp only: ct du cm dm)
qed
lemma carrier_base_change_commutator_one:
  assumes P: "P \<in> carrier_weyl E" and Q: "Q \<in> carrier_weyl E"
    and eq: "op_comp Q P - op_comp P Q = id"
  shows "op_comp (concrete_base_change f Q) (concrete_base_change f P) -
    op_comp (concrete_base_change f P) (concrete_base_change f Q) = id"
  using arg_cong[OF eq, of "concrete_base_change f"]
  by (simp only: carrier_base_change_diff[OF carrier_weyl_comp[OF Q P] carrier_weyl_comp[OF P Q]]
      carrier_base_change_comp[OF Q P] carrier_base_change_comp[OF P Q] carrier_base_change_id)

end

section \<open>Carrier Ordered Word Descent\<close>

context dixmier_carrier_char_zero_embedding
begin

lemma carrier_operator_words:
  assumes G: "G \<subseteq> carrier_weyl E" and w: "w \<in> operator_words G"
  shows "w \<in> carrier_weyl E"
  using w
proof (induction rule: operator_words.induct)
  case (generator w) show ?case by (rule subsetD[OF G generator])
next
  case one show ?case by (rule carrier_weyl_id)
next
  case (comp u v) show ?case by (rule carrier_weyl_comp[OF comp.IH])
qed

theorem carrier_operator_words_lift:
  assumes G: "G \<subseteq> carrier_weyl E"
    and z: "z \<in> operator_words (concrete_base_change f ` G)"
  shows "\<exists>w. w \<in> operator_words G \<and> concrete_base_change f w = z"
  using z
proof (induction rule: operator_words.induct)
  case (generator z)
  then obtain w where w: "w \<in> G" "concrete_base_change f w = z" by blast
  show ?case using operator_words.generator[OF w(1)] w(2) by blast
next
  case one
  show ?case by (intro exI[of _ id] conjI operator_words.one) (simp only: carrier_base_change_id)
next
  case (comp x y)
  obtain u where u: "u \<in> operator_words G" "concrete_base_change f u = x"
    using comp.IH(1) by blast
  obtain v where v: "v \<in> operator_words G" "concrete_base_change f v = y"
    using comp.IH(2) by blast
  have "concrete_base_change f (op_comp u v) = op_comp x y"
    using carrier_base_change_comp[OF carrier_operator_words[OF G u(1)]
        carrier_operator_words[OF G v(1)]] u(2) v(2) by simp
  then show ?case using operator_words.comp[OF u(1) v(1)] by blast
qed

theorem carrier_adjoin_mem_descends:
  assumes G: "G \<subseteq> carrier_weyl E" and T: "T \<in> carrier_weyl E"
    and generated: "concrete_base_change f T \<in> op_adjoin (concrete_base_change f ` G)"
  shows "T \<in> op_adjoin G"
proof -
  have image_in_weyl: "concrete_base_change f ` G \<subseteq> weyl_algebra"
    using G by (auto intro: carrier_base_change_in_weyl dest: carrier_weyl_in_weyl)
  have span:
    "concrete_base_change f T \<in> operator_span (operator_words (concrete_base_change f ` G))"
    using generated op_adjoin_eq_word_span[OF image_in_weyl] by simp
  obtain A a where finite_A: "finite A" and words_A: "A \<subseteq> operator_words (concrete_base_change f ` G)"
    and expansion: "(\<Sum>z\<in>A. operator_scale (a z) z) = concrete_base_change f T"
    using span unfolding operator_span_explicit by blast
  let ?w = "\<lambda>z. SOME w. w \<in> operator_words G \<and> concrete_base_change f w = z"
  have choice: "?w z \<in> operator_words G \<and> concrete_base_change f (?w z) = z"
    if "z \<in> A" for z
  proof -
    have zin: "z \<in> operator_words (concrete_base_change f ` G)" using words_A that by blast
    have ex: "\<exists>w. w \<in> operator_words G \<and> concrete_base_change f w = z"
      by (rule carrier_operator_words_lift[OF G zin])
    show ?thesis by (rule someI_ex[OF ex])
  qed
  have source_members: "?w z \<in> carrier_weyl E" if "z \<in> A" for z
    by (rule carrier_operator_words[OF G]) (use choice[OF that] in blast)
  have maps: "concrete_base_change f (?w z) = z" if "z \<in> A" for z
    using choice[OF that] by blast
  have equality:
    "(\<Sum>z\<in>A. (\<lambda>p. smult (a z) (concrete_base_change f (?w z) p))) = concrete_base_change f T"
  proof -
    have "(\<Sum>z\<in>A. (\<lambda>p. smult (a z) (concrete_base_change f (?w z) p))) =
        (\<Sum>z\<in>A. operator_scale (a z) z)"
      by (intro sum.cong refl) (simp add: maps operator_scale_def)
    also have "\<dots> = concrete_base_change f T" by (rule expansion)
    finally show ?thesis .
  qed
  have solution: "\<exists>a :: 'l poly_operator \<Rightarrow> 'l.
    (\<Sum>z\<in>A. (\<lambda>p. smult (a z) (concrete_base_change f (?w z) p))) = concrete_base_change f T"
    using equality by blast
  obtain b where recovered: "(\<Sum>z\<in>A. (\<lambda>p. smult (b z) (?w z p))) = T"
    using carrier_finite_weyl_span_descends[OF finite_A source_members T solution] by blast
  have "(\<Sum>z\<in>A. (\<lambda>p. smult (b z) (?w z p))) \<in> op_adjoin G"
  proof (rule op_adjoin_sum)
    fix z assume "z \<in> A"
    then have "?w z \<in> operator_words G" using choice by blast
    then show "(\<lambda>p. smult (b z) (?w z p)) \<in> op_adjoin G"
      by (intro op_adjoin_smult operator_words_in_adjoin)
  qed
  then show ?thesis by (simp only: recovered)
qed

text \<open>Only X and Y are descended here. An arbitrary source Weyl operator
need not have coefficients in E; the final K-algebra closure supplies its scalars.\<close>
theorem carrier_adjoin_eq_weyl_descends:
  assumes G: "G \<subseteq> carrier_weyl E"
    and generated: "op_adjoin (concrete_base_change f ` G) = weyl_algebra"
  shows "op_adjoin G = weyl_algebra"
proof -
  have gw: "G \<subseteq> weyl_algebra" using G by (auto dest: carrier_weyl_in_weyl)
  have algebra: "op_subalgebra (op_adjoin G)"
    by (rule op_adjoin_subalgebra) (use gw in \<open>auto intro: weyl_linear\<close>)
  have x: "x_op \<in> op_adjoin G"
  proof (rule carrier_adjoin_mem_descends[OF G carrier_weyl_x])
    show "concrete_base_change f x_op \<in> op_adjoin (concrete_base_change f ` G)"
      by (simp only: generated carrier_base_change_x weyl_x)
  qed
  have y: "y_op \<in> op_adjoin G"
  proof (rule carrier_adjoin_mem_descends[OF G carrier_weyl_y])
    show "concrete_base_change f y_op \<in> op_adjoin (concrete_base_change f ` G)"
      by (simp only: generated carrier_base_change_y weyl_y)
  qed
  show ?thesis by (rule subset_antisym[OF weyl_nested_adjoin[OF gw] weyl_least[OF algebra x y]])
qed

theorem carrier_pair_generation_descends:
  assumes P: "P \<in> carrier_weyl E" and Q: "Q \<in> carrier_weyl E"
    and generated: "op_adjoin {concrete_base_change f P, concrete_base_change f Q} = weyl_algebra"
  shows "op_adjoin {P,Q} = weyl_algebra"
proof (rule carrier_adjoin_eq_weyl_descends)
  show "{P,Q} \<subseteq> carrier_weyl E" using P Q by auto
  show "op_adjoin (concrete_base_change f ` {P,Q}) = weyl_algebra" using generated by simp
qed

end

section \<open>Carrier Mass Transport\<close>

context dixmier_carrier_char_zero_embedding
begin

lemma carrier_base_change_pair_support:
  "T \<in> carrier_weyl E \<Longrightarrow> pbw_pair_support (concrete_base_change f T) = pbw_pair_support T"
  unfolding pbw_pair_support_def by (rule carrier_base_change_support)
lemma carrier_base_change_mass:
  assumes T: "T \<in> carrier_weyl E"
  shows "weyl_mass (concrete_base_change f T) = weyl_mass T"
proof -
  have tw: "T \<in> weyl_algebra" by (rule carrier_weyl_in_weyl[OF T])
  have src: "finite (pbw_pair_support T)" by (rule weyl_finite_pbw_pair_support[OF tw])
  have supp: "pbw_pair_support (concrete_base_change f T) = pbw_pair_support T"
    by (rule carrier_base_change_pair_support[OF T])
  have tgt: "finite (pbw_pair_support (concrete_base_change f T))" using src supp by simp
  show ?thesis
    by (simp only: weyl_mass_def pbw_symbol_support_finite[OF tgt] weyl_symbol_support[OF tw] supp)
qed

theorem carrier_mass_six_generation_transfer:
  fixes P Q :: "'k poly_operator"
  assumes P: "P \<in> carrier_weyl E" and Q: "Q \<in> carrier_weyl E"
    and comm: "op_comp Q P - op_comp P Q = id"
    and mass: "weyl_mass P \<le> 6"
    and target_generation: "\<And>A B :: 'l poly_operator.
      A \<in> weyl_algebra \<Longrightarrow> B \<in> weyl_algebra \<Longrightarrow>
      op_comp B A - op_comp A B = id \<Longrightarrow> weyl_mass A \<le> 6 \<Longrightarrow>
      op_adjoin {A,B} = weyl_algebra"
  shows "op_adjoin {P,Q} = weyl_algebra"
proof (rule carrier_pair_generation_descends[OF P Q])
  have pc: "concrete_base_change f P \<in> weyl_algebra"
    by (rule carrier_base_change_in_weyl[OF carrier_weyl_in_weyl[OF P]])
  have qc: "concrete_base_change f Q \<in> weyl_algebra"
    by (rule carrier_base_change_in_weyl[OF carrier_weyl_in_weyl[OF Q]])
  have cc: "op_comp (concrete_base_change f Q) (concrete_base_change f P) -
      op_comp (concrete_base_change f P) (concrete_base_change f Q) = id"
    by (rule carrier_base_change_commutator_one[OF P Q comm])
  have mc: "weyl_mass (concrete_base_change f P) \<le> 6"
    using mass by (simp only: carrier_base_change_mass[OF P])
  show "op_adjoin {concrete_base_change f P, concrete_base_change f Q} = weyl_algebra"
    by (rule target_generation[OF pc qc cc mc])
qed

end

section \<open>Conditional Carrier Assembly\<close>

text \<open>This is a conditional assembly adapter. The countable embedding and
complex generation premises are explicit assumptions of this adapter; the final
generation theorem discharges them with proved results.\<close>

theorem conditional_carrier_mass_six_generation:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes embedding_gate: "\<And>E :: 'k set.
      division_subring_on E \<Longrightarrow> countable E \<Longrightarrow>
      \<exists>f :: 'k \<Rightarrow> complex. dixmier_carrier_field_embedding E f"
    and complex_generation: "\<And>A B :: complex poly_operator.
      A \<in> weyl_algebra \<Longrightarrow> B \<in> weyl_algebra \<Longrightarrow>
      op_comp B A - op_comp A B = id \<Longrightarrow> weyl_mass A \<le> 6 \<Longrightarrow>
      op_adjoin {A,B} = weyl_algebra"
    and P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and comm: "op_comp Q P - op_comp P Q = id"
    and mass: "weyl_mass P \<le> 6"
  shows "op_adjoin {P,Q} = weyl_algebra"
proof -
  obtain E where closed: "division_subring_on E" and count: "countable E"
    and coeff: "\<forall>a b. pbw_coeff P a b \<in> E \<and> pbw_coeff Q a b \<in> E"
    using exists_countable_pbw_coefficient_carrier[OF P Q] by blast
  obtain f :: "'k \<Rightarrow> complex" where emb: "dixmier_carrier_field_embedding E f"
    using embedding_gate[OF closed count] by blast
  interpret carrier: dixmier_carrier_char_zero_embedding E f
    unfolding dixmier_carrier_char_zero_embedding_def by (rule emb)
  have pe: "P \<in> carrier_weyl E" using P coeff unfolding carrier_weyl_def by blast
  have qe: "Q \<in> carrier_weyl E" using Q coeff unfolding carrier_weyl_def by blast
  show ?thesis
    by (rule carrier.carrier_mass_six_generation_transfer[OF pe qe comm mass complex_generation])
qed

end
