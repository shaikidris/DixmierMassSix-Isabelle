theory Typed_Field_Base_Change
  imports "HOL.Vector_Spaces" Weyl_PBW_Core
begin

text \<open>Typed field descent via \<^verbatim>\<open>HOL.Vector_Spaces\<close>, char-0 recovery, concrete field base
change, finite Weyl span descent, and operator word spans.\<close>

section \<open>Typed Field Descent\<close>

text \<open>This is the whole-type field-extension result F0. It does not instantiate
its scalar type with a value-level subfield carrier.\<close>

locale dixmier_field_embedding =
  fixes i :: "'k::field \<Rightarrow> 'l::field"
  assumes map_one: "i 1 = 1"
    and map_add: "i (a + b) = i a + i b"
    and map_mult: "i (a * b) = i a * i b"
    and injective: "inj i"
begin

interpretation source: vector_space "(*) :: 'k \<Rightarrow> 'k \<Rightarrow> 'k"
  by standard (simp_all add: algebra_simps)

interpretation target: vector_space "\<lambda>a z. i a * z"
  by standard (simp_all add: map_one map_add map_mult algebra_simps)

interpretation pair: vector_space_pair "(*) :: 'k \<Rightarrow> 'k \<Rightarrow> 'k"
    "\<lambda>a z. i a * z"
  by (rule vector_space_pair.intro[OF source.vector_space_axioms target.vector_space_axioms])

lemma embedding_linear:
  "Vector_Spaces.linear (*) (\<lambda>a z. i a * z) i"
  unfolding Vector_Spaces.linear_iff
  using source.vector_space_axioms target.vector_space_axioms map_add map_mult
  by blast

theorem exists_field_extension_retraction:
  "\<exists>r :: 'l \<Rightarrow> 'k.
    Vector_Spaces.linear (\<lambda>a z. i a * z) (*) r \<and> (\<forall>a. r (i a) = a)"
proof -
  obtain r where r: "Vector_Spaces.linear (\<lambda>a z. i a * z) (*) r" "r \<circ> i = id"
    using pair.linear_injective_left_inverse[OF embedding_linear injective] by blast
  have "\<forall>a. r (i a) = a"
    using r(2) by (simp add: fun_eq_iff)
  then show ?thesis using r(1) by blast
qed

theorem finite_linear_system_descends:
  fixes J :: "'j set" and A :: "'m \<Rightarrow> 'j \<Rightarrow> 'k" and b :: "'m \<Rightarrow> 'k"
  assumes finite_J: "finite J"
    and solution: "\<exists>x :: 'j \<Rightarrow> 'l. \<forall>m.
      (\<Sum>j\<in>J. i (A m j) * x j) = i (b m)"
  shows "\<exists>y :: 'j \<Rightarrow> 'k. \<forall>m. (\<Sum>j\<in>J. A m j * y j) = b m"
proof -
  obtain r where rlin: "Vector_Spaces.linear (\<lambda>a z. i a * z) (*) r"
    and retract: "\<forall>a. r (i a) = a"
    using exists_field_extension_retraction by blast
  interpret r: Vector_Spaces.linear "\<lambda>a z. i a * z" "(*) :: 'k \<Rightarrow> 'k \<Rightarrow> 'k" r
    by (rule rlin)
  obtain x where x: "\<forall>m. (\<Sum>j\<in>J. i (A m j) * x j) = i (b m)"
    using solution by blast
  show ?thesis
  proof (intro exI[of _ "\<lambda>j. r (x j)"] allI)
    fix m
    have "r (\<Sum>j\<in>J. i (A m j) * x j) = r (i (b m))"
      using x by simp
    then show "(\<Sum>j\<in>J. A m j * r (x j)) = b m"
      by (simp only: r.sum r.scale retract)
  qed
qed

corollary finite_type_linear_system_descends:
  fixes A :: "'m \<Rightarrow> 'j::finite \<Rightarrow> 'k" and b :: "'m \<Rightarrow> 'k"
  assumes "\<exists>x :: 'j \<Rightarrow> 'l. \<forall>m.
      (\<Sum>j\<in>UNIV. i (A m j) * x j) = i (b m)"
  shows "\<exists>y :: 'j \<Rightarrow> 'k. \<forall>m. (\<Sum>j\<in>UNIV. A m j * y j) = b m"
  using finite_linear_system_descends[OF finite_UNIV assms] .

end

section \<open>Embedded Field Recovery\<close>

text \<open>The target coefficient type remains merely a field. Its needed
factorial nonvanishing is derived from a characteristic-zero source embedding,
not installed as an extra type-class assumption.\<close>

lemma coeff_poly_normal_monomial_factorial_nonzero:
  assumes fnz: "of_nat (fact j) \<noteq> (0 :: 'a::field)"
  shows "coeff_poly (normal_monomial a b :: 'a poly_operator) j =
    (if j = b then [:0, 1:] ^ a else 0)"
proof -
  have terms: "(\<Sum>k\<in>{..<Suc j}. smult ((-1) ^ (j-k) * of_nat (j choose k))
      ([:0, 1:] ^ (j-k) * normal_monomial a b ([:0, 1:] ^ k))) =
    smult (\<Sum>k\<in>{..<Suc j}. (-1) ^ (j-k) * of_nat (j choose k) * falling_coeff k b)
      ([:0, 1:] ^ (a+j-b))"
    unfolding smult_sum
    by (intro sum.cong refl normal_coefficient_term) auto
  show ?thesis
    using fnz
    unfolding coeff_poly_def terms alternating_binomial_falling
    by (cases "j = b") (simp_all add: smult_smult fnz)
qed

locale dixmier_char_zero_embedding = dixmier_field_embedding i
  for i :: "'k::field_char_0 \<Rightarrow> 'l::field"
begin

interpretation embedding_additive: additive i
  by standard (rule map_add)

lemma map_zero [simp]: "i 0 = 0"
  by (rule embedding_additive.zero)

lemma map_of_nat [simp]: "i (of_nat n) = of_nat n"
  by (induction n) (simp_all add: of_nat_Suc map_add map_one)

lemma target_of_nat_eq_zero:
  "(of_nat n :: 'l) = 0 \<longleftrightarrow> n = 0"
proof
  assume h: "(of_nat n :: 'l) = 0"
  have "i (of_nat n) = i 0" using h by simp
  then have "(of_nat n :: 'k) = 0" by (rule injD[OF injective])
  then show "n = 0" by simp
next
  assume "n = 0" then show "(of_nat n :: 'l) = 0" by simp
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

section \<open>Concrete Field Base Change\<close>

definition extend_pbw_coeffs :: "('k \<Rightarrow> 'l) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'k) \<Rightarrow> nat \<times> nat \<Rightarrow> 'l" where
  "extend_pbw_coeffs i c = i \<circ> c"

definition concrete_base_change :: "('k::field \<Rightarrow> 'l::field) \<Rightarrow> 'k poly_operator \<Rightarrow> 'l poly_operator" where
  "concrete_base_change i T = finite_normal_sum
    {u. pbw_coeff T (fst u) (snd u) \<noteq> 0}
    (\<lambda>u. i (pbw_coeff T (fst u) (snd u)))"

lemma bc_weyl_add:
  "T \<in> weyl_algebra \<Longrightarrow> U \<in> weyl_algebra \<Longrightarrow> T+U \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.add)
lemma bc_weyl_comp:
  "T \<in> weyl_algebra \<Longrightarrow> U \<in> weyl_algebra \<Longrightarrow> op_comp T U \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.comp)
lemma bc_weyl_smult:
  "T \<in> weyl_algebra \<Longrightarrow> (\<lambda>p. smult c (T p)) \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_smult)
lemma bc_weyl_sum:
  "(\<And>u. u \<in> S \<Longrightarrow> T u \<in> weyl_algebra) \<Longrightarrow> (\<Sum>u\<in>S. T u) \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_sum)
lemma bc_pbw_coeff_sum:
  "pbw_coeff (\<Sum>u\<in>S. T u) a b = (\<Sum>u\<in>S. pbw_coeff (T u) a b)"
proof -
  interpret c: additive "\<lambda>T. pbw_coeff T a b"
    by standard (rule pbw_coeff_add)
  show ?thesis by (rule c.sum)
qed

lemma bc_weyl_diff:
  "T \<in> weyl_algebra \<Longrightarrow> U \<in> weyl_algebra \<Longrightarrow> T-U \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.diff)
lemma bc_pbw_coeff_diff:
  "pbw_coeff (T-U) a b = pbw_coeff T a b - pbw_coeff U a b"
proof -
  interpret c: additive "\<lambda>T. pbw_coeff T a b"
    by standard (rule pbw_coeff_add)
  show ?thesis by (rule c.diff)
qed

context dixmier_char_zero_embedding
begin

interpretation coefficient_map: additive i
  by standard (rule map_add)

lemma map_eq_zero_iff [simp]: "i a = 0 \<longleftrightarrow> a = 0"
  using injective map_zero by (metis injD)

lemma embedding_sum:
  "i (\<Sum>u\<in>S. c u) = (\<Sum>u\<in>S. i (c u))"
  by (induction S rule: infinite_finite_induct) (simp_all add: map_add)

lemma extend_pbw_coeffs_support:
  "{u. extend_pbw_coeffs i c u \<noteq> 0} = {u. c u \<noteq> 0}"
  by (simp add: extend_pbw_coeffs_def)

lemma concrete_base_change_in_weyl:
  assumes "T \<in> weyl_algebra"
  shows "concrete_base_change i T \<in> weyl_algebra"
  unfolding concrete_base_change_def
  by (rule finite_normal_sum_in_weyl[OF weyl_pbw_finite_support[OF assms]])

lemma pbw_coeff_concrete_base_change:
  assumes "T \<in> weyl_algebra"
  shows "pbw_coeff (concrete_base_change i T) a b = i (pbw_coeff T a b)"
  unfolding concrete_base_change_def
  by (cases "pbw_coeff T a b = 0")
     (simp_all add: target_pbw_coeff_finite_normal_sum[OF weyl_pbw_finite_support[OF assms]])

lemma concrete_base_change_finite_normal_sum:
  assumes "finite S"
  shows "concrete_base_change i (finite_normal_sum S c) = finite_normal_sum S (i \<circ> c)"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change i (finite_normal_sum S c) \<in> weyl_algebra"
    by (intro concrete_base_change_in_weyl finite_normal_sum_in_weyl assms)
  show "finite_normal_sum S (i \<circ> c) \<in> weyl_algebra"
    by (rule finite_normal_sum_in_weyl[OF assms])
  fix a b
  show "pbw_coeff (concrete_base_change i (finite_normal_sum S c)) a b =
      pbw_coeff (finite_normal_sum S (i \<circ> c)) a b"
    by (simp add: pbw_coeff_concrete_base_change[OF finite_normal_sum_in_weyl[OF assms]]
        pbw_coeff_finite_normal_sum[OF assms] target_pbw_coeff_finite_normal_sum[OF assms])
qed

lemma concrete_base_change_zero [simp]: "concrete_base_change i 0 = 0"
  using concrete_base_change_finite_normal_sum[OF finite.emptyI, of "\<lambda>_. 0"] by simp

lemma concrete_base_change_normal_monomial:
  "concrete_base_change i (normal_monomial a b) = normal_monomial a b"
  using concrete_base_change_finite_normal_sum[of "{(a,b)}" "\<lambda>_. 1"]
  by (simp add: finite_normal_sum_def map_one)

lemma concrete_base_change_id [simp]: "concrete_base_change i id = id"
  using concrete_base_change_normal_monomial[of 0 0] by simp
lemma concrete_base_change_x [simp]: "concrete_base_change i x_op = x_op"
  using concrete_base_change_normal_monomial[of 1 0] by (simp add: normal_monomial_def)
lemma concrete_base_change_y [simp]: "concrete_base_change i y_op = y_op"
  using concrete_base_change_normal_monomial[of 0 1] by (simp add: normal_monomial_def)

lemma concrete_base_change_add:
  assumes "T \<in> weyl_algebra" "U \<in> weyl_algebra"
  shows "concrete_base_change i (T+U) = concrete_base_change i T + concrete_base_change i U"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change i (T+U) \<in> weyl_algebra"
    by (intro concrete_base_change_in_weyl bc_weyl_add assms)
  show "concrete_base_change i T + concrete_base_change i U \<in> weyl_algebra"
    by (intro bc_weyl_add concrete_base_change_in_weyl assms)
  fix a b
  show "pbw_coeff (concrete_base_change i (T+U)) a b =
      pbw_coeff (concrete_base_change i T + concrete_base_change i U) a b"
    by (simp add: pbw_coeff_concrete_base_change[OF bc_weyl_add[OF assms]]
        pbw_coeff_add pbw_coeff_concrete_base_change[OF assms(1)]
        pbw_coeff_concrete_base_change[OF assms(2)] map_add)
qed

lemma concrete_base_change_smult:
  assumes "T \<in> weyl_algebra"
  shows "concrete_base_change i (\<lambda>p. smult c (T p)) =
    (\<lambda>p. smult (i c) (concrete_base_change i T p))"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change i (\<lambda>p. smult c (T p)) \<in> weyl_algebra"
    by (intro concrete_base_change_in_weyl bc_weyl_smult assms)
  show "(\<lambda>p. smult (i c) (concrete_base_change i T p)) \<in> weyl_algebra"
    by (intro bc_weyl_smult concrete_base_change_in_weyl assms)
  fix a b
  show "pbw_coeff (concrete_base_change i (\<lambda>p. smult c (T p))) a b =
      pbw_coeff (\<lambda>p. smult (i c) (concrete_base_change i T p)) a b"
    by (simp add: pbw_coeff_concrete_base_change[OF bc_weyl_smult[OF assms]]
        pbw_coeff_smult pbw_coeff_concrete_base_change[OF assms] map_mult)
qed

lemma concrete_base_change_sum:
  assumes "\<And>u. u \<in> S \<Longrightarrow> T u \<in> weyl_algebra"
  shows "concrete_base_change i (\<Sum>u\<in>S. T u) = (\<Sum>u\<in>S. concrete_base_change i (T u))"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change i (\<Sum>u\<in>S. T u) \<in> weyl_algebra"
    by (intro concrete_base_change_in_weyl bc_weyl_sum assms)
  show "(\<Sum>u\<in>S. concrete_base_change i (T u)) \<in> weyl_algebra"
    by (intro bc_weyl_sum concrete_base_change_in_weyl assms)
  fix a b
  show "pbw_coeff (concrete_base_change i (\<Sum>u\<in>S. T u)) a b =
      pbw_coeff (\<Sum>u\<in>S. concrete_base_change i (T u)) a b"
    by (simp add: pbw_coeff_concrete_base_change[OF bc_weyl_sum[OF assms]]
        bc_pbw_coeff_sum embedding_sum pbw_coeff_concrete_base_change[OF assms])
qed

lemma concrete_base_change_scalar:
  "concrete_base_change i (op_scalar c) = op_scalar (i c)"
  using concrete_base_change_smult[of id c]
  by (simp add: weyl_algebra_def op_scalar_def)

lemma concrete_base_change_support:
  assumes "T \<in> weyl_algebra"
  shows "{u. pbw_coeff (concrete_base_change i T) (fst u) (snd u) \<noteq> 0} =
    {u. pbw_coeff T (fst u) (snd u) \<noteq> 0}"
  by (simp add: pbw_coeff_concrete_base_change[OF assms])

lemma concrete_base_change_injective:
  assumes "T \<in> weyl_algebra" "U \<in> weyl_algebra"
    "concrete_base_change i T = concrete_base_change i U"
  shows "T = U"
proof (rule weyl_pbw_injective[OF assms(1,2)])
  fix a b
  have "i (pbw_coeff T a b) = i (pbw_coeff U a b)"
    using arg_cong[OF assms(3), of "\<lambda>V. pbw_coeff V a b"]
    by (simp add: pbw_coeff_concrete_base_change[OF assms(1)]
        pbw_coeff_concrete_base_change[OF assms(2)])
  then show "pbw_coeff T a b = pbw_coeff U a b" by (rule injD[OF injective])
qed

lemma concrete_base_change_zero_reflection:
  assumes "T \<in> weyl_algebra" "concrete_base_change i T = 0"
  shows "T = 0"
  by (rule concrete_base_change_injective[OF assms(1)])
     (simp_all add: weyl_algebra_def assms(2))


lemma concrete_base_change_diff:
  assumes "T \<in> weyl_algebra" "U \<in> weyl_algebra"
  shows "concrete_base_change i (T-U) = concrete_base_change i T - concrete_base_change i U"
proof (rule target_weyl_pbw_injective)
  show "concrete_base_change i (T-U) \<in> weyl_algebra"
    by (intro concrete_base_change_in_weyl bc_weyl_diff assms)
  show "concrete_base_change i T - concrete_base_change i U \<in> weyl_algebra"
    by (intro bc_weyl_diff concrete_base_change_in_weyl assms)
  fix a b
  show "pbw_coeff (concrete_base_change i (T-U)) a b =
      pbw_coeff (concrete_base_change i T - concrete_base_change i U) a b"
    by (simp add: pbw_coeff_concrete_base_change[OF bc_weyl_diff[OF assms]]
        bc_pbw_coeff_diff pbw_coeff_concrete_base_change[OF assms(1)]
        pbw_coeff_concrete_base_change[OF assms(2)] coefficient_map.diff)
qed

lemma concrete_base_change_normal_terms:
  "concrete_base_change i (\<Sum>u\<in>S. (\<lambda>p. smult (c u) (normal_monomial (a u) (b u) p))) =
    (\<Sum>u\<in>S. (\<lambda>p. smult (i (c u)) (normal_monomial (a u) (b u) p)))"
proof -
  have mem: "(\<lambda>p. smult (c u) (normal_monomial (a u) (b u) p)) \<in> weyl_algebra" for u
    by (intro bc_weyl_smult normal_monomial_in_weyl)
  show ?thesis
    by (simp only: concrete_base_change_sum[OF mem]
        concrete_base_change_smult[OF normal_monomial_in_weyl] concrete_base_change_normal_monomial)
qed

lemma concrete_base_change_normal_triple_sum:
  "concrete_base_change i
     (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<in>I u v.
       (\<lambda>p. smult (c u v k) (normal_monomial (a u v k) (b u v k) p))) =
     (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<in>I u v.
       (\<lambda>p. smult (i (c u v k)) (normal_monomial (a u v k) (b u v k) p)))"
proof -
  have inner: "(\<Sum>k\<in>I u v. (\<lambda>p. smult (c u v k)
      (normal_monomial (a u v k) (b u v k) p))) \<in> weyl_algebra" for u v
    by (intro bc_weyl_sum bc_weyl_smult normal_monomial_in_weyl)
  have middle: "(\<Sum>v\<in>T. \<Sum>k\<in>I u v. (\<lambda>p. smult (c u v k)
      (normal_monomial (a u v k) (b u v k) p))) \<in> weyl_algebra" for u
    by (intro bc_weyl_sum inner)
  show ?thesis
    by (simp only: concrete_base_change_sum[OF middle] concrete_base_change_sum[OF inner]
        concrete_base_change_normal_terms)
qed

lemma concrete_base_change_finite_product:
  assumes "finite S" "finite T"
  shows "concrete_base_change i (op_comp (finite_normal_sum S c) (finite_normal_sum T d)) =
    op_comp (finite_normal_sum S (i \<circ> c)) (finite_normal_sum T (i \<circ> d))"
  by (simp only: finite_normal_sum_mul[OF assms] concrete_base_change_normal_triple_sum
      map_mult map_of_nat comp_apply)

lemma concrete_base_change_comp:
  assumes "T \<in> weyl_algebra" "U \<in> weyl_algebra"
  shows "concrete_base_change i (op_comp T U) = op_comp (concrete_base_change i T) (concrete_base_change i U)"
proof -
  obtain c where cf: "finite {u. c u \<noteq> 0}" and cT: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF assms(1)] by blast
  obtain d where df: "finite {u. d u \<noteq> 0}" and dU: "finite_normal_sum {u. d u \<noteq> 0} d = U"
    using weyl_exists_finite_coordinates[OF assms(2)] by blast
  have cMap: "concrete_base_change i T = finite_normal_sum {u. c u \<noteq> 0} (i \<circ> c)"
    using concrete_base_change_finite_normal_sum[OF cf, of c] cT by simp
  have dMap: "concrete_base_change i U = finite_normal_sum {u. d u \<noteq> 0} (i \<circ> d)"
    using concrete_base_change_finite_normal_sum[OF df, of d] dU by simp
  show ?thesis
    using concrete_base_change_finite_product[OF cf df, of c d]
    by (simp only: cT dU cMap dMap)
qed

lemma concrete_base_change_commutator_one:
  assumes "P \<in> weyl_algebra" "Q \<in> weyl_algebra"
    "op_comp Q P - op_comp P Q = id"
  shows "op_comp (concrete_base_change i Q) (concrete_base_change i P) -
    op_comp (concrete_base_change i P) (concrete_base_change i Q) = id"
proof -
  have "concrete_base_change i (op_comp Q P - op_comp P Q) = concrete_base_change i id"
    using assms(3) by simp
  then show ?thesis
    by (simp add: concrete_base_change_diff[OF bc_weyl_comp[OF assms(2,1)] bc_weyl_comp[OF assms(1,2)]]
        concrete_base_change_comp[OF assms(1,2)] concrete_base_change_comp[OF assms(2,1)])
qed

end

section \<open>Finite Weyl Span Descent\<close>

context dixmier_char_zero_embedding
begin

theorem finite_weyl_span_descends:
  fixes J :: "'j set" and v :: "'j \<Rightarrow> 'k poly_operator" and T :: "'k poly_operator"
  assumes finite_J: "finite J"
    and vectors: "\<And>j. j \<in> J \<Longrightarrow> v j \<in> weyl_algebra"
    and target: "T \<in> weyl_algebra"
    and solution: "\<exists>a :: 'j \<Rightarrow> 'l.
      (\<Sum>j\<in>J. (\<lambda>p. smult (a j) (concrete_base_change i (v j) p))) = concrete_base_change i T"
  shows "\<exists>b :: 'j \<Rightarrow> 'k. (\<Sum>j\<in>J. (\<lambda>p. smult (b j) (v j p))) = T"
proof -
  obtain r where rlin: "Vector_Spaces.linear (\<lambda>a z. i a * z) (*) r"
    and rfix: "\<forall>a. r (i a) = a"
    using exists_field_extension_retraction by blast
  interpret rlin: Vector_Spaces.linear "\<lambda>a z. i a * z" "(*) :: 'k \<Rightarrow> 'k \<Rightarrow> 'k" r
    by (rule rlin)
  obtain a where equality:
    "(\<Sum>j\<in>J. (\<lambda>p. smult (a j) (concrete_base_change i (v j) p))) = concrete_base_change i T"
    using solution by blast
  let ?S = "\<Sum>j\<in>J. (\<lambda>p. smult (r (a j)) (v j p))"
  have source_sum: "?S \<in> weyl_algebra"
    by (intro bc_weyl_sum bc_weyl_smult vectors)
  have result: "?S = T"
  proof (rule weyl_pbw_injective[OF source_sum target])
    fix u w
    have coordinates: "(\<Sum>j\<in>J. a j * i (pbw_coeff (v j) u w)) = i (pbw_coeff T u w)"
      using arg_cong[OF equality, of "\<lambda>V. pbw_coeff V u w"]
      by (simp add: bc_pbw_coeff_sum pbw_coeff_smult
          pbw_coeff_concrete_base_change[OF vectors] pbw_coeff_concrete_base_change[OF target])
    have retracted_term: "r (a j * i (pbw_coeff (v j) u w)) = r (a j) * pbw_coeff (v j) u w" for j
    proof -
      have "r (a j * i (pbw_coeff (v j) u w)) = r (i (pbw_coeff (v j) u w) * a j)"
        by (simp only: mult.commute)
      also have "\<dots> = pbw_coeff (v j) u w * r (a j)" by (rule rlin.scale)
      also have "\<dots> = r (a j) * pbw_coeff (v j) u w" by (rule mult.commute)
      finally show ?thesis .
    qed
    have "(\<Sum>j\<in>J. r (a j) * pbw_coeff (v j) u w) = pbw_coeff T u w"
      using arg_cong[OF coordinates, of r]
      by (simp only: rlin.sum retracted_term rfix)
    then show "pbw_coeff ?S u w = pbw_coeff T u w"
      by (simp only: bc_pbw_coeff_sum pbw_coeff_smult)
  qed
  show ?thesis by (rule exI[of _ "\<lambda>j. r (a j)"]) (rule result)
qed

corollary finite_type_weyl_span_descends:
  fixes v :: "'j::finite \<Rightarrow> 'k poly_operator" and T :: "'k poly_operator"
  assumes vectors: "\<And>j. v j \<in> weyl_algebra"
    and target: "T \<in> weyl_algebra"
    and solution: "\<exists>a :: 'j \<Rightarrow> 'l.
      (\<Sum>j\<in>UNIV. (\<lambda>p. smult (a j) (concrete_base_change i (v j) p))) = concrete_base_change i T"
  shows "\<exists>b :: 'j \<Rightarrow> 'k. (\<Sum>j\<in>UNIV. (\<lambda>p. smult (b j) (v j p))) = T"
  by (rule finite_weyl_span_descends[OF finite_UNIV _ target solution]) (rule vectors)

lemma empty_family_descent_control:
  assumes "T \<in> weyl_algebra" "concrete_base_change i T = 0"
  shows "T = 0"
proof -
  have sol: "\<exists>a :: nat \<Rightarrow> 'l.
    (\<Sum>j\<in>{}. (\<lambda>p. smult (a j) (concrete_base_change i (0 :: 'k poly_operator) p))) = concrete_base_change i T"
    using assms(2) by simp
  obtain b :: "nat \<Rightarrow> 'k" where "(\<Sum>j\<in>{}. (\<lambda>p. smult (b j) ((0 :: 'k poly_operator) p))) = T"
    using finite_weyl_span_descends[OF finite.emptyI _ assms(1) sol] by auto
  then show ?thesis by simp
qed

end

section \<open>Operator Word Span\<close>

definition operator_scale :: "'a::field \<Rightarrow> 'a poly_operator \<Rightarrow> 'a poly_operator" where
  "operator_scale c T = (\<lambda>p. smult c (T p))"

interpretation operator_module: module "operator_scale :: 'a::field \<Rightarrow> 'a poly_operator \<Rightarrow> 'a poly_operator"
  by standard (simp_all add: operator_scale_def fun_eq_iff smult_add_right smult_add_left)

definition operator_span :: "'a::field poly_operator set \<Rightarrow> 'a poly_operator set" where
  "operator_span S = module.span operator_scale S"

lemma operator_span_zero: "0 \<in> operator_span S"
  unfolding operator_span_def by (rule operator_module.span_zero)
lemma operator_span_base: "T \<in> S \<Longrightarrow> T \<in> operator_span S"
  unfolding operator_span_def by (rule operator_module.span_base)
lemma operator_span_add:
  "T \<in> operator_span S \<Longrightarrow> U \<in> operator_span S \<Longrightarrow> T+U \<in> operator_span S"
  unfolding operator_span_def by (rule operator_module.span_add)
lemma operator_span_diff:
  "T \<in> operator_span S \<Longrightarrow> U \<in> operator_span S \<Longrightarrow> T-U \<in> operator_span S"
  unfolding operator_span_def by (rule operator_module.span_diff)
lemma operator_span_scale:
  "T \<in> operator_span S \<Longrightarrow> operator_scale c T \<in> operator_span S"
  unfolding operator_span_def by (rule operator_module.span_scale)
lemma operator_span_induct_alt [consumes 1, case_names base step]:
  assumes "T \<in> operator_span S" "P 0"
    "\<And>c x y. x \<in> S \<Longrightarrow> P y \<Longrightarrow> P (operator_scale c x + y)"
  shows "P T"
  using assms unfolding operator_span_def by (rule operator_module.span_induct_alt)
lemma operator_span_explicit:
  "T \<in> operator_span S \<longleftrightarrow>
    (\<exists>A c. finite A \<and> A \<subseteq> S \<and> (\<Sum>u\<in>A. operator_scale (c u) u) = T)"
  by (auto simp: operator_span_def operator_module.span_explicit eq_commute)

inductive_set operator_words :: "'a::field poly_operator set \<Rightarrow> 'a poly_operator set" for G where
  generator: "T \<in> G \<Longrightarrow> T \<in> operator_words G"
| one: "id \<in> operator_words G"
| comp: "T \<in> operator_words G \<Longrightarrow> U \<in> operator_words G \<Longrightarrow> op_comp T U \<in> operator_words G"

lemma operator_words_in_adjoin:
  "T \<in> operator_words G \<Longrightarrow> T \<in> op_adjoin G"
proof (induction rule: operator_words.induct)
  case (generator T) then show ?case by (rule op_adjoin.generator)
next
  case one show ?case by (rule op_adjoin_id)
next
  case (comp T U) show ?case by (rule op_adjoin.comp[OF comp.IH])
qed
lemma operator_words_in_weyl:
  assumes "G \<subseteq> weyl_algebra" "T \<in> operator_words G"
  shows "T \<in> weyl_algebra"
  using operator_words_in_adjoin[OF assms(2)] weyl_nested_adjoin[OF assms(1)] by blast
lemma operator_words_linear:
  "G \<subseteq> weyl_algebra \<Longrightarrow> T \<in> operator_words G \<Longrightarrow> poly_linear T"
  by (intro weyl_linear operator_words_in_weyl)

lemma operator_scale_linear:
  "poly_linear T \<Longrightarrow> poly_linear (operator_scale c T)"
  unfolding operator_scale_def by (rule poly_linear_smult)
lemma operator_span_linear:
  assumes "T \<in> operator_span S" "\<And>U. U \<in> S \<Longrightarrow> poly_linear U"
  shows "poly_linear T"
  using assms(1)
proof (induction rule: operator_span_induct_alt)
  case base show ?case by (rule poly_linear_zero)
next
  case (step c x y)
  have xlin: "poly_linear x" by (rule assms(2)[OF step.hyps])
  show ?case by (rule poly_linear_add[OF operator_scale_linear[OF xlin] step.IH])
qed

lemma word_comp_zero_left: "op_comp 0 T = 0"
  by (rule ext) (simp add: op_comp_def)
lemma word_comp_zero_right:
  "poly_linear T \<Longrightarrow> op_comp T 0 = 0"
  by (rule ext) (simp add: op_comp_def poly_linear_zero_image)
lemma word_comp_scale_left:
  "op_comp (operator_scale c T) U = operator_scale c (op_comp T U)"
  by (simp add: operator_scale_def op_comp_def)
lemma word_comp_scale_right:
  "poly_linear T \<Longrightarrow> op_comp T (operator_scale c U) = operator_scale c (op_comp T U)"
  by (auto simp: operator_scale_def op_comp_def poly_linear_def)

lemma operator_span_left_word:
  assumes G: "G \<subseteq> weyl_algebra" and W: "W \<in> operator_words G"
    and U: "U \<in> operator_span (operator_words G)"
  shows "op_comp W U \<in> operator_span (operator_words G)"
proof -
  have lin: "poly_linear W" by (rule operator_words_linear[OF G W])
  from U show ?thesis
  proof (induction rule: operator_span_induct_alt)
    case base show ?case by (simp only: word_comp_zero_right[OF lin]) (rule operator_span_zero)
  next
    case (step c x y)
    have left: "op_comp W x \<in> operator_span (operator_words G)"
      by (rule operator_span_base, rule operator_words.comp[OF W step.hyps(1)])
    show ?case
      by (simp only: op_comp_add_right[OF lin] word_comp_scale_right[OF lin])
         (rule operator_span_add[OF operator_span_scale[OF left] step.IH])
  qed
qed

lemma operator_span_words_comp:
  assumes G: "G \<subseteq> weyl_algebra"
    and T: "T \<in> operator_span (operator_words G)"
    and U: "U \<in> operator_span (operator_words G)"
  shows "op_comp T U \<in> operator_span (operator_words G)"
  using T
proof (induction rule: operator_span_induct_alt)
  case base show ?case by (simp only: word_comp_zero_left) (rule operator_span_zero)
next
  case (step c x y)
  have left: "op_comp x U \<in> operator_span (operator_words G)"
    by (rule operator_span_left_word[OF G step.hyps(1) U])
  show ?case
    by (simp only: op_comp_add_left word_comp_scale_left)
       (rule operator_span_add[OF operator_span_scale[OF left] step.IH])
qed

lemma operator_word_span_subalgebra:
  assumes G: "G \<subseteq> weyl_algebra"
  shows "op_subalgebra (operator_span (operator_words G))"
proof -
  have lin: "poly_linear T" if "T \<in> operator_span (operator_words G)" for T
    by (rule operator_span_linear[OF that]) (rule operator_words_linear[OF G])
  have scalar: "op_scalar c \<in> operator_span (operator_words G)" for c
  proof -
    have "operator_scale c id \<in> operator_span (operator_words G)"
      by (intro operator_span_scale operator_span_base operator_words.one)
    then show ?thesis by (simp add: operator_scale_def op_scalar_def)
  qed
  show ?thesis unfolding op_subalgebra_def
  proof (intro conjI ballI allI)
    fix T assume "T \<in> operator_span (operator_words G)"
    then show "poly_linear T" by (rule lin)
  next
    fix c show "op_scalar c \<in> operator_span (operator_words G)" by (rule scalar)
  next
    fix T U
    assume t: "T \<in> operator_span (operator_words G)"
      and u: "U \<in> operator_span (operator_words G)"
    show "T+U \<in> operator_span (operator_words G)" by (rule operator_span_add[OF t u])
  next
    fix T U
    assume t: "T \<in> operator_span (operator_words G)"
      and u: "U \<in> operator_span (operator_words G)"
    show "T-U \<in> operator_span (operator_words G)" by (rule operator_span_diff[OF t u])
  next
    fix T U
    assume t: "T \<in> operator_span (operator_words G)"
      and u: "U \<in> operator_span (operator_words G)"
    show "op_comp T U \<in> operator_span (operator_words G)"
      by (rule operator_span_words_comp[OF G t u])
  qed
qed

lemma operator_span_words_le_adjoin:
  "T \<in> operator_span (operator_words G) \<Longrightarrow> T \<in> op_adjoin G"
proof (induction rule: operator_span_induct_alt)
  case base show ?case by (rule op_adjoin_zero)
next
  case (step c x y)
  have "operator_scale c x \<in> op_adjoin G"
    unfolding operator_scale_def
    by (rule op_adjoin_smult[OF operator_words_in_adjoin[OF step.hyps(1)]])
  then show ?case by (rule op_adjoin.add[OF _ step.IH])
qed

lemma op_adjoin_eq_word_span:
  assumes "G \<subseteq> weyl_algebra"
  shows "op_adjoin G = operator_span (operator_words G)"
proof (rule subset_antisym)
  show "op_adjoin G \<subseteq> operator_span (operator_words G)"
  proof (rule op_adjoin_least)
    show "G \<subseteq> operator_span (operator_words G)"
      by (auto intro: operator_span_base operator_words.generator)
    show "op_subalgebra (operator_span (operator_words G))"
      by (rule operator_word_span_subalgebra[OF assms])
  qed
  show "operator_span (operator_words G) \<subseteq> op_adjoin G"
    by (auto intro: operator_span_words_le_adjoin)
qed

end
