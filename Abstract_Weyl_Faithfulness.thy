theory Abstract_Weyl_Faithfulness
  imports Free_Word_Quotient
begin

text \<open>Universal free-word evaluation, abstract normal-order span, specializations, and
abstract finite coordinates.\<close>

section \<open>Free Word Universal\<close>

text \<open>Ordered evaluation in a carrier-based, possibly noncommutative target.
False is X and True is Y. No nontriviality or injectivity assumption is used.\<close>

fun universal_word_list :: "('a,'r) ring_scheme \<Rightarrow> (bool \<Rightarrow> 'a) \<Rightarrow> bool list \<Rightarrow> 'a" where
  "universal_word_list R g [] = monoid.one R"
| "universal_word_list R g (b#bs) = monoid.mult R (g b) (universal_word_list R g bs)"

definition universal_word :: "('a,'r) ring_scheme \<Rightarrow> (bool \<Rightarrow> 'a) \<Rightarrow> weyl_word \<Rightarrow> 'a" where
  "universal_word R g w = (case w of Word bs \<Rightarrow> universal_word_list R g bs)"

definition universal_free_eval :: "('a,'r) ring_scheme \<Rightarrow> ('k::field \<Rightarrow> 'a) \<Rightarrow>
    (bool \<Rightarrow> 'a) \<Rightarrow> 'k weyl_free \<Rightarrow> 'a" where
  "universal_free_eval R s g f = central_lcomb R s (universal_word R g)
    (Poly_Mapping.keys f) (Poly_Mapping.lookup f)"

locale free_word_evaluation = central_scalar_ring R s
  for R :: "('a,'r) ring_scheme" and s :: "'k::field \<Rightarrow> 'a" +
  fixes g :: "bool \<Rightarrow> 'a"
  assumes generators_closed: "\<And>b. g b \<in> carrier R"
begin

lemma word_list_closed: "universal_word_list R g bs \<in> carrier R"
proof (induction bs)
  case Nil
  show ?case unfolding universal_word_list.simps by (rule scalar.S.one_closed)
next
  case (Cons b bs)
  show ?case unfolding universal_word_list.simps
    by (rule scalar.S.m_closed[OF generators_closed Cons.IH])
qed

lemma word_closed: "universal_word R g w \<in> carrier R"
  by (cases w) (simp only: universal_word_def weyl_word.case word_list_closed)

lemma word_basis_closed: "universal_word R g \<in> S \<rightarrow> carrier R"
  by (auto simp only: Pi_def intro: word_closed)

lemma word_list_append:
  "universal_word_list R g (us@vs) =
    monoid.mult R (universal_word_list R g us) (universal_word_list R g vs)"
proof (induction us)
  case Nil
  show ?case
    by (simp only: append_Nil universal_word_list.simps scalar.S.l_one[OF word_list_closed])
next
  case (Cons b bs)
  show ?case
    by (simp only: append_Cons universal_word_list.simps Cons.IH
      scalar.S.m_assoc[OF generators_closed word_list_closed word_list_closed])
qed

lemma word_add:
  "universal_word R g (u+v) = monoid.mult R (universal_word R g u) (universal_word R g v)"
  by (cases u; cases v)
     (simp only: free_word_add universal_word_def weyl_word.case word_list_append)

lemma word_zero: "universal_word R g 0 = monoid.one R"
  by (simp only: free_word_zero universal_word_def weyl_word.case universal_word_list.simps)

lemma word_generator: "universal_word R g (Word [b]) = g b"
  by (simp only: universal_word_def weyl_word.case universal_word_list.simps
      scalar.S.r_one[OF generators_closed])

lemma free_eval_closed: "universal_free_eval R s g f \<in> carrier R"
  unfolding universal_free_eval_def by (rule lcomb_closed[OF word_basis_closed])

lemma free_eval_zero: "universal_free_eval R s g 0 = ring.zero R"
  by (simp only: universal_free_eval_def Poly_Mapping.keys_zero lcomb_empty)

lemma free_eval_on:
  assumes fin: "finite S" and sub: "Poly_Mapping.keys f \<subseteq> S"
  shows "universal_free_eval R s g f = central_lcomb R s (universal_word R g) S (Poly_Mapping.lookup f)"
  unfolding universal_free_eval_def
proof (rule lcomb_extend[OF fin sub word_basis_closed])
  fix u assume "u \<in> S - Poly_Mapping.keys f"
  then show "Poly_Mapping.lookup f u = 0"
    by (simp add: Poly_Mapping.not_in_keys_iff_lookup_eq_zero[symmetric])
qed

lemma free_eval_single:
  "universal_free_eval R s g (Poly_Mapping.single w c) = monoid.mult R (s c) (universal_word R g w)"
proof -
  have sub: "Poly_Mapping.keys (Poly_Mapping.single w c) \<subseteq> {w}"
    by (simp only: Poly_Mapping.keys_single; split if_splits; simp)
  have fin: "finite {w}" by simp
  have "universal_free_eval R s g (Poly_Mapping.single w c) =
    central_lcomb R s (universal_word R g) {w} (Poly_Mapping.lookup (Poly_Mapping.single w c))"
    by (rule free_eval_on[OF fin sub])
  also have "... = central_lcomb R s (universal_word R g) {w} (\<lambda>v. if v=w then c else 0)"
    by (rule lcomb_cong[OF word_basis_closed])
       (simp only: Poly_Mapping.lookup_single when_def eq_commute)
  also have "... = monoid.mult R (s c) (universal_word R g w)"
    by (rule lcomb_single[OF singletonI fin word_basis_closed])
  finally show ?thesis .
qed

lemma free_eval_add:
  "universal_free_eval R s g (f+h) =
    ring.add R (universal_free_eval R s g f) (universal_free_eval R s g h)"
proof -
  let ?S = "Poly_Mapping.keys f \<union> Poly_Mapping.keys h"
  have fin: "finite ?S" by simp
  have f:
    "universal_free_eval R s g f = central_lcomb R s (universal_word R g) ?S (Poly_Mapping.lookup f)"
    by (rule free_eval_on[OF fin]) (rule Un_upper1)
  have h:
    "universal_free_eval R s g h = central_lcomb R s (universal_word R g) ?S (Poly_Mapping.lookup h)"
    by (rule free_eval_on[OF fin]) (rule Un_upper2)
  have "universal_free_eval R s g (f+h) =
    central_lcomb R s (universal_word R g) ?S (\<lambda>w. Poly_Mapping.lookup f w + Poly_Mapping.lookup h w)"
    by (subst free_eval_on[OF fin Poly_Mapping.keys_add];
        rule lcomb_cong[OF word_basis_closed]; rule Poly_Mapping.lookup_add)
  also have "... = ring.add R (universal_free_eval R s g f) (universal_free_eval R s g h)"
    by (simp only: lcomb_add[OF word_basis_closed] f h)
  finally show ?thesis .
qed

lemma central_product:
  assumes u: "u \<in> carrier R" and v: "v \<in> carrier R"
  shows "monoid.mult R (monoid.mult R (s a) u) (monoid.mult R (s b) v) =
    monoid.mult R (s (a*b)) (monoid.mult R u v)"
proof -
  have middle: "monoid.mult R u (monoid.mult R (s b) v) =
    monoid.mult R (s b) (monoid.mult R u v)"
  proof -
    have "monoid.mult R u (monoid.mult R (s b) v) = monoid.mult R (monoid.mult R u (s b)) v"
      by (rule scalar.S.m_assoc[OF u scalar_closed v, symmetric])
    also have "... = monoid.mult R (monoid.mult R (s b) u) v"
      by (simp only: scalar_central[OF u])
    also have "... = monoid.mult R (s b) (monoid.mult R u v)"
      by (rule scalar.S.m_assoc[OF scalar_closed u v])
    finally show ?thesis .
  qed
  have "monoid.mult R (monoid.mult R (s a) u) (monoid.mult R (s b) v) =
    monoid.mult R (s a) (monoid.mult R u (monoid.mult R (s b) v))"
    by (rule scalar.S.m_assoc[OF scalar_closed u scalar.S.m_closed[OF scalar_closed v]])
  also have "... = monoid.mult R (s a) (monoid.mult R (s b) (monoid.mult R u v))"
    by (simp only: middle)
  also have "... = monoid.mult R (s (a*b)) (monoid.mult R u v)"
    by (simp only: scalar_mult;
        rule scalar.S.m_assoc[OF scalar_closed scalar_closed scalar.S.m_closed[OF u v], symmetric])
  finally show ?thesis .
qed

lemma free_eval_single_product:
  "universal_free_eval R s g (Poly_Mapping.single u a * Poly_Mapping.single v b) =
    monoid.mult R (universal_free_eval R s g (Poly_Mapping.single u a))
      (universal_free_eval R s g (Poly_Mapping.single v b))"
  by (simp only: Poly_Mapping.mult_single free_eval_single word_add
      central_product[OF word_closed word_closed])

lemma free_eval_mult:
  "universal_free_eval R s g (f*h) = monoid.mult R (universal_free_eval R s g f) (universal_free_eval R s g h)"
proof (induction f rule: free_induct)
  case zero
  show ?case by (simp only: mult_zero_left free_eval_zero scalar.S.l_null[OF free_eval_closed])
next
  case (add f k)
  show ?case
    by (simp only: distrib_right free_eval_add add.IH
      scalar.S.l_distr[OF free_eval_closed free_eval_closed free_eval_closed])
next
  case (single u a)
  show ?case
  proof (induction h rule: free_induct)
    case zero
    show ?case by (simp only: mult_zero_right free_eval_zero scalar.S.r_null[OF free_eval_closed])
  next
    case (add h k)
    show ?case
      by (simp only: distrib_left free_eval_add add.IH
        scalar.S.r_distr[OF free_eval_closed free_eval_closed free_eval_closed])
  next
    case (single v b)
    show ?case by (rule free_eval_single_product)
  qed
qed

lemma free_eval_scalar: "universal_free_eval R s g (free_scalar c) = s c"
  by (simp only: free_scalar_def free_eval_single word_zero scalar.S.r_one[OF scalar_closed])

lemma free_eval_one: "universal_free_eval R s g 1 = monoid.one R"
  using free_eval_scalar[of 1] by (simp only: free_scalar_one scalar_one)

lemma free_eval_X: "universal_free_eval R s g free_X = g False"
  by (simp only: free_X_def free_eval_single word_generator scalar_one
      scalar.S.l_one[OF generators_closed])

lemma free_eval_Y: "universal_free_eval R s g free_Y = g True"
  by (simp only: free_Y_def free_eval_single word_generator scalar_one
      scalar.S.l_one[OF generators_closed])

lemma free_eval_ring_hom:
  "universal_free_eval R s g \<in> ring_hom (free_ring :: 'k weyl_free ring) R"
  by (rule ring_hom_memI)
     (simp_all only: free_ring_simps free_eval_closed free_eval_mult free_eval_add free_eval_one)

lemma free_eval_ring_hom_ring:
  "ring_hom_ring (free_ring :: 'k weyl_free ring) R (universal_free_eval R s g)"
  by (rule ring_hom_ringI2[OF free_ring_is_ring scalar.S.ring_axioms free_eval_ring_hom])

lemma free_eval_unique:
  assumes hom: "h \<in> ring_hom (free_ring :: 'k weyl_free ring) R"
    and scalars: "\<And>c. h (free_scalar c) = s c"
    and X: "h free_X = g False" and Y: "h free_Y = g True"
  shows "h = universal_free_eval R s g"
proof -
  interpret H: ring_hom_ring "(free_ring :: 'k weyl_free ring)" R h
    by (rule ring_hom_ringI2[OF free_ring_is_ring scalar.S.ring_axioms hom])
  have hzero: "h 0 = ring.zero R" using H.hom_zero by (simp only: free_ring_simps)
  have hone: "h 1 = monoid.one R" using H.hom_one by (simp only: free_ring_simps)
  have hadd: "h (a+b) = ring.add R (h a) (h b)" for a b
    using H.hom_add[of a b] by (simp only: free_ring_simps UNIV_I)
  have hmult: "h (a*b) = monoid.mult R (h a) (h b)" for a b
    using H.hom_mult[of a b] by (simp only: free_ring_simps UNIV_I)
  have hgen: "h (Poly_Mapping.single (Word [b]) 1) = g b" for b
    using X Y by (cases b) (simp_all only: free_X_def free_Y_def)
  have hword: "h (Poly_Mapping.single (Word bs) 1) = universal_word_list R g bs" for bs
  proof (induction bs)
    case Nil
    show ?case
      by (simp only: free_word_zero[symmetric] Poly_Mapping.single_one hone
          universal_word_list.simps)
  next
    case (Cons b bs)
    have factor: "(Poly_Mapping.single (Word (b#bs)) 1 :: 'k weyl_free) =
      Poly_Mapping.single (Word [b]) 1 * Poly_Mapping.single (Word bs) 1"
      by (simp only: free_mult_single mult_1_left append_Cons append_Nil)
    show ?case by (simp only: factor hmult hgen Cons.IH universal_word_list.simps)
  qed
  have hsingle: "h (Poly_Mapping.single w c) = universal_free_eval R s g (Poly_Mapping.single w c)"
    for w c
  proof (cases w)
    case (Word bs)
    have factor:
      "(Poly_Mapping.single w c :: 'k weyl_free) = free_scalar c * Poly_Mapping.single w 1"
      by (simp only: free_scalar_def Poly_Mapping.mult_single add_0_left mult_1_right)
    show ?thesis
      by (subst factor; simp only: hmult scalars Word hword free_eval_mult free_eval_scalar
        free_eval_single universal_word_def weyl_word.case scalar_one scalar.S.l_one[OF word_list_closed])
  qed
  show ?thesis
  proof (rule ext)
    fix f :: "'k weyl_free"
    show "h f = universal_free_eval R s g f"
      by (induction f rule: free_induct)
         (simp_all only: hzero free_eval_zero hadd free_eval_add hsingle)
  qed
qed

text \<open>Uniqueness is equality of total functions because the source carrier
is UNIV; no corresponding full-carrier hypothesis is imposed on the target.\<close>

theorem free_universal_property:
  "\<exists>!h :: 'k weyl_free \<Rightarrow> 'a.
    h \<in> ring_hom free_ring R \<and> (\<forall>c. h (free_scalar c) = s c) \<and>
    h free_X = g False \<and> h free_Y = g True"
proof (rule ex1I[of _ "universal_free_eval R s g"])
  show "universal_free_eval R s g \<in> ring_hom free_ring R \<and>
    (\<forall>c. universal_free_eval R s g (free_scalar c) = s c) \<and>
    universal_free_eval R s g free_X = g False \<and> universal_free_eval R s g free_Y = g True"
    using free_eval_ring_hom free_eval_scalar free_eval_X free_eval_Y by blast
  fix h :: "'k weyl_free \<Rightarrow> 'a"
  assume h: "h \<in> ring_hom free_ring R \<and> (\<forall>c. h (free_scalar c) = s c) \<and>
    h free_X = g False \<and> h free_Y = g True"
  show "h = universal_free_eval R s g"
    by (rule free_eval_unique) (use h in auto)
qed

end

section \<open>Abstract Normal Span\<close>

definition abstract_normal_monomial :: "nat \<Rightarrow> nat \<Rightarrow> 'k::field weyl_free set" where
  "abstract_normal_monomial i j = monoid.mult abstract_weyl_ring
    (pow abstract_weyl_ring abstract_X i) (pow abstract_weyl_ring abstract_Y j)"

inductive_set abstract_normal_span :: "'k::field weyl_free set set" where
  monomial: "abstract_normal_monomial i j \<in> abstract_normal_span"
| zero: "ring.zero abstract_weyl_ring \<in> abstract_normal_span"
| add: "z \<in> abstract_normal_span \<Longrightarrow> w \<in> abstract_normal_span \<Longrightarrow>
    ring.add abstract_weyl_ring z w \<in> abstract_normal_span"
| scalar: "z \<in> abstract_normal_span \<Longrightarrow>
    monoid.mult abstract_weyl_ring (abstract_scalar c) z \<in> abstract_normal_span"

text \<open>This context has only a static coefficient-type marker and no
mathematical assumptions. Its central-ring structure is proved from the actual
quotient. No evaluation, coefficient extraction or faithfulness is used below.\<close>

locale abstract_normal_arithmetic =
  fixes K :: "'k::field itself"
begin

sublocale W: central_scalar_ring "(abstract_weyl_ring :: 'k weyl_free set ring)" abstract_scalar
  by (rule abstract_central_scalar_ring)

abbreviation Q :: "'k weyl_free set ring" where "Q \<equiv> abstract_weyl_ring"
abbreviation qm where "qm \<equiv> monoid.mult Q"
abbreviation qa where "qa \<equiv> ring.add Q"
abbreviation q0 where "q0 \<equiv> ring.zero Q"
abbreviation q1 where "q1 \<equiv> monoid.one Q"
abbreviation qX :: "'k weyl_free set" where "qX \<equiv> abstract_X"
abbreviation qY :: "'k weyl_free set" where "qY \<equiv> abstract_Y"
abbreviation qpow where "qpow \<equiv> (pow Q :: 'k weyl_free set \<Rightarrow> nat \<Rightarrow> 'k weyl_free set)"

declare quotient_X_closed [simp] quotient_Y_closed [simp] quotient_scalar_closed [simp]

lemma x_power_closed [simp]: "qpow qX n \<in> carrier Q"
  by (rule W.scalar.S.nat_pow_closed[OF quotient_X_closed])
lemma y_power_closed [simp]: "qpow qY n \<in> carrier Q"
  by (rule W.scalar.S.nat_pow_closed[OF quotient_Y_closed])
lemma abstract_normal_monomial_closed [simp]: "abstract_normal_monomial i j \<in> carrier Q"
  unfolding abstract_normal_monomial_def
    by (rule W.scalar.S.m_closed[OF x_power_closed y_power_closed])
lemma abstract_span_closed:
  "z \<in> abstract_normal_span \<Longrightarrow> z \<in> carrier Q"
  by (induction rule: abstract_normal_span.induct)
     (blast intro: abstract_normal_monomial_closed W.scalar.S.zero_closed
       W.scalar.S.a_closed W.scalar.S.m_closed quotient_scalar_closed)+
lemma abstract_normal_monomial_zero:
  "(abstract_normal_monomial 0 0 :: 'k weyl_free set) = q1"
  by (simp add: abstract_normal_monomial_def)
lemma abstract_normal_monomial_X:
  "(abstract_normal_monomial 1 0 :: 'k weyl_free set) = qX"
  by (simp add: abstract_normal_monomial_def quotient_X_closed)
lemma abstract_normal_monomial_Y:
  "(abstract_normal_monomial 0 1 :: 'k weyl_free set) = qY"
  by (simp add: abstract_normal_monomial_def quotient_Y_closed)
lemma abstract_one_in_span: "q1 \<in> abstract_normal_span"
  by (subst abstract_normal_monomial_zero[symmetric]) (rule abstract_normal_span.monomial)
lemma abstract_X_in_span: "qX \<in> abstract_normal_span"
  by (subst abstract_normal_monomial_X[symmetric]) (rule abstract_normal_span.monomial)
lemma abstract_Y_in_span: "qY \<in> abstract_normal_span"
  by (subst abstract_normal_monomial_Y[symmetric]) (rule abstract_normal_span.monomial)

lemma abstract_y_power_succ_mul_x:
  "qm (qpow qY (Suc n)) qX =
    qa (qm qX (qpow qY (Suc n))) (qm (abstract_scalar (of_nat (Suc n))) (qpow qY n))"
proof (induction n)
  case 0
  show ?case
    by (simp add: abstract_relation abstract_scalar_one quotient_X_closed quotient_Y_closed)
next
  case (Suc n)
  have pn: "qm (qpow qY n) qY = qpow qY (Suc n)"
    by (simp only: W.scalar.S.nat_pow_Suc)
  have ps: "qm (qpow qY (Suc n)) qY = qpow qY (Suc (Suc n))"
    by (simp only: W.scalar.S.nat_pow_Suc)
  have cast_eq: "(of_nat (Suc (Suc n)) :: 'k) = of_nat (Suc n) + 1"
    by (simp add: of_nat_Suc add.commute)
  have scalar_step:
    "abstract_scalar (of_nat (Suc (Suc n))) = qa (abstract_scalar (of_nat (Suc n))) q1"
    by (simp only: cast_eq abstract_scalar_add abstract_scalar_one)
  have coeff: "qa (qm (abstract_scalar (of_nat (Suc n))) (qpow qY (Suc n))) (qpow qY (Suc n)) =
      qm (abstract_scalar (of_nat (Suc (Suc n)))) (qpow qY (Suc n))"
    by (simp only: scalar_step
        W.scalar.S.l_distr[OF quotient_scalar_closed W.scalar.S.one_closed y_power_closed]
      W.scalar.S.l_one[OF y_power_closed])
  have rearrange: "qa (qm (qa (qm qX (qpow qY (Suc n)))
        (qm (abstract_scalar (of_nat (Suc n))) (qpow qY n))) qY) (qpow qY (Suc n)) =
      qa (qm qX (qm (qpow qY (Suc n)) qY))
        (qa (qm (abstract_scalar (of_nat (Suc n))) (qm (qpow qY n) qY)) (qpow qY (Suc n)))"
    using quotient_X_closed[where 'k='k] quotient_Y_closed[where 'k='k]
      y_power_closed[of n] y_power_closed[of "Suc n"] quotient_scalar_closed[of "of_nat (Suc n) :: 'k"]
    by algebra
  have "qm (qpow qY (Suc (Suc n))) qX = qm (qpow qY (Suc n)) (qm qY qX)"
      by (simp only: ps[symmetric])
         (rule W.scalar.S.m_assoc[OF y_power_closed quotient_Y_closed quotient_X_closed])
  also have "... = qm (qpow qY (Suc n)) (qa (qm qX qY) q1)"
      by (simp only: abstract_relation)
  also have "... = qa (qm (qm (qpow qY (Suc n)) qX) qY) (qpow qY (Suc n))"
      by (simp only: W.scalar.S.r_distr[OF
          W.scalar.S.m_closed[OF quotient_X_closed quotient_Y_closed] W.scalar.S.one_closed y_power_closed]
        W.scalar.S.r_one[OF y_power_closed]
        W.scalar.S.m_assoc[OF y_power_closed quotient_X_closed quotient_Y_closed])
  also have "... = qa (qm (qa (qm qX (qpow qY (Suc n)))
          (qm (abstract_scalar (of_nat (Suc n))) (qpow qY n))) qY) (qpow qY (Suc n))"
      by (simp only: Suc.IH)
  also have "... = qa (qm qX (qpow qY (Suc (Suc n))))
          (qa (qm (abstract_scalar (of_nat (Suc n))) (qpow qY (Suc n))) (qpow qY (Suc n)))"
      by (simp only: rearrange pn ps)
  also have "... = qa (qm qX (qpow qY (Suc (Suc n))))
          (qm (abstract_scalar (of_nat (Suc (Suc n)))) (qpow qY (Suc n)))"
      by (simp only: coeff)
  finally show ?case .
qed

lemma abstract_normal_monomial_right_x_zero:
  "qm (abstract_normal_monomial i 0) qX = (abstract_normal_monomial (Suc i) 0 :: 'k weyl_free set)"
  by (simp add: abstract_normal_monomial_def quotient_X_closed)

lemma abstract_normal_monomial_right_x_succ:
  "qm (abstract_normal_monomial i (Suc j)) qX =
    qa (abstract_normal_monomial (Suc i) (Suc j))
      (qm (abstract_scalar (of_nat (Suc j))) (abstract_normal_monomial i j))"
proof -
  have coeff: "qm (qpow qX i) (abstract_scalar (of_nat (Suc j))) =
    qm (abstract_scalar (of_nat (Suc j))) (qpow qX i)"
    by (rule quotient_scalar_central[OF x_power_closed, symmetric])
  have px: "qm (qpow qX i) qX = qpow qX (Suc i)"
    by (simp only: W.scalar.S.nat_pow_Suc)
  have "qm (abstract_normal_monomial i (Suc j)) qX =
      qm (qpow qX i) (qm (qpow qY (Suc j)) qX)"
      unfolding abstract_normal_monomial_def
      by (rule W.scalar.S.m_assoc[OF x_power_closed y_power_closed quotient_X_closed])
  also have "... = qm (qpow qX i) (qa (qm qX (qpow qY (Suc j)))
        (qm (abstract_scalar (of_nat (Suc j))) (qpow qY j)))"
      by (simp only: abstract_y_power_succ_mul_x)
  also have "... = qa (qm (qm (qpow qX i) qX) (qpow qY (Suc j)))
        (qm (qm (qpow qX i) (abstract_scalar (of_nat (Suc j)))) (qpow qY j))"
      using x_power_closed[of i] y_power_closed[of j] y_power_closed[of "Suc j"]
        quotient_X_closed[where 'k='k] quotient_scalar_closed[of "of_nat (Suc j) :: 'k"]
      by algebra
  also have "... = qa (abstract_normal_monomial (Suc i) (Suc j))
        (qm (abstract_scalar (of_nat (Suc j))) (abstract_normal_monomial i j))"
      unfolding abstract_normal_monomial_def
      by (simp only: px coeff; rule arg_cong2[where f=qa, OF refl])
         (rule W.scalar.S.m_assoc[OF quotient_scalar_closed x_power_closed y_power_closed])
  finally show ?thesis .
qed

lemma abstract_normal_monomial_right_x_in_span:
  "qm (abstract_normal_monomial i j) qX \<in> abstract_normal_span"
proof (cases j)
  case 0
  then show ?thesis
    by (simp only: abstract_normal_monomial_right_x_zero abstract_normal_span.monomial)
next
  case (Suc n)
  then show ?thesis
    by (simp only: abstract_normal_monomial_right_x_succ)
       (intro abstract_normal_span.add abstract_normal_span.scalar abstract_normal_span.monomial)
qed

lemma abstract_normal_monomial_right_y:
  "qm (abstract_normal_monomial i j) qY = (abstract_normal_monomial i (Suc j) :: 'k weyl_free set)"
  unfolding abstract_normal_monomial_def
  by (simp only: W.scalar.S.nat_pow_Suc)
     (rule W.scalar.S.m_assoc[OF x_power_closed y_power_closed quotient_Y_closed])

lemma abstract_span_right_x:
  "z \<in> abstract_normal_span \<Longrightarrow> qm z qX \<in> abstract_normal_span"
proof (induction rule: abstract_normal_span.induct)
  case (monomial i j) show ?case by (rule abstract_normal_monomial_right_x_in_span)
next
  case zero show ?case
    by (simp only: W.scalar.S.l_null[OF quotient_X_closed] abstract_normal_span.zero)
next
  case (add z w)
  have eq: "qm (qa z w) qX = qa (qm z qX) (qm w qX)"
    by (rule W.scalar.S.l_distr[OF abstract_span_closed[OF add.hyps(1)]
      abstract_span_closed[OF add.hyps(2)] quotient_X_closed])
  show ?case unfolding eq by (rule abstract_normal_span.add[OF add.IH])
next
  case (scalar z c)
  have eq: "qm (qm (abstract_scalar c) z) qX = qm (abstract_scalar c) (qm z qX)"
    by (rule W.scalar.S.m_assoc[OF quotient_scalar_closed abstract_span_closed[OF scalar.hyps] quotient_X_closed])
  show ?case unfolding eq by (rule abstract_normal_span.scalar[OF scalar.IH])
qed

lemma abstract_span_right_y:
  "z \<in> abstract_normal_span \<Longrightarrow> qm z qY \<in> abstract_normal_span"
proof (induction rule: abstract_normal_span.induct)
  case (monomial i j) show ?case
    by (simp only: abstract_normal_monomial_right_y abstract_normal_span.monomial)
next
  case zero show ?case
    by (simp only: W.scalar.S.l_null[OF quotient_Y_closed] abstract_normal_span.zero)
next
  case (add z w)
  have eq: "qm (qa z w) qY = qa (qm z qY) (qm w qY)"
    by (rule W.scalar.S.l_distr[OF abstract_span_closed[OF add.hyps(1)]
      abstract_span_closed[OF add.hyps(2)] quotient_Y_closed])
  show ?case unfolding eq by (rule abstract_normal_span.add[OF add.IH])
next
  case (scalar z c)
  have eq: "qm (qm (abstract_scalar c) z) qY = qm (abstract_scalar c) (qm z qY)"
    by (rule W.scalar.S.m_assoc[OF quotient_scalar_closed abstract_span_closed[OF scalar.hyps] quotient_Y_closed])
  show ?case unfolding eq by (rule abstract_normal_span.scalar[OF scalar.IH])
qed

lemma abstract_word_in_span:
  "abstract_mk (Poly_Mapping.single (Word bs) 1) \<in> (abstract_normal_span :: 'k weyl_free set set)"
proof (induction bs rule: rev_induct)
  case Nil
  have "(Poly_Mapping.single (Word []) 1 :: 'k weyl_free) = 1"
    by (simp only: free_word_zero[symmetric] Poly_Mapping.single_one)
  then show ?case by (simp only: abstract_mk_one abstract_one_in_span)
next
  case (snoc b bs)
  have word: "(Poly_Mapping.single (Word (bs@[b])) 1 :: 'k weyl_free) =
    Poly_Mapping.single (Word bs) 1 * (if b then free_Y else free_X)"
    by (cases b) (simp_all add: free_X_def free_Y_def free_mult_single)
  show ?case unfolding word abstract_mk_mult
    using abstract_span_right_x[OF snoc.IH] abstract_span_right_y[OF snoc.IH]
    by (cases b)
       (simp_all only: if_True if_False abstract_X_def[symmetric] abstract_Y_def[symmetric])
qed

lemma abstract_single_in_span:
  "abstract_mk (Poly_Mapping.single w c) \<in> (abstract_normal_span :: 'k weyl_free set set)"
proof -
  obtain bs where w: "w = Word bs" by (cases w) auto
  have factor: "(Poly_Mapping.single w c :: 'k weyl_free) = free_scalar c * Poly_Mapping.single w 1"
    by (simp only: free_scalar_def Poly_Mapping.mult_single add.left_neutral mult.right_neutral)
  have mapped: "abstract_mk (Poly_Mapping.single w c) =
    qm (abstract_scalar c) (abstract_mk (Poly_Mapping.single w 1))"
    by (subst factor) (simp only: abstract_mk_mult abstract_scalar_def)
  have base:
    "abstract_mk (Poly_Mapping.single w 1) \<in> (abstract_normal_span :: 'k weyl_free set set)"
    unfolding w by (rule abstract_word_in_span)
  show ?thesis by (simp only: mapped) (rule abstract_normal_span.scalar[OF base])
qed

lemma abstract_free_image_in_span:
  "abstract_mk f \<in> (abstract_normal_span :: 'k weyl_free set set)"
proof (induction f rule: free_induct)
  case zero show ?case by (simp only: abstract_mk_zero abstract_normal_span.zero)
next
  case (add f g)
  show ?case unfolding abstract_mk_add by (rule abstract_normal_span.add[OF add.IH])
next
  case (single w c) show ?case by (rule abstract_single_in_span)
qed

lemma abstract_normal_span_eq_carrier:
  "(abstract_normal_span :: 'k weyl_free set set) = carrier Q"
proof (rule antisym)
  show "abstract_normal_span \<subseteq> carrier Q" by (rule subsetI) (erule abstract_span_closed)
  show "carrier Q \<subseteq> abstract_normal_span"
  proof
    fix z assume "z \<in> carrier Q"
    then obtain f where "z = abstract_mk f" using quotient_representative by blast
    then show "z \<in> abstract_normal_span" by (simp only: abstract_free_image_in_span)
  qed
qed

lemma abstract_normal_span_mult:
  assumes "z \<in> abstract_normal_span" "w \<in> abstract_normal_span"
  shows "qm z w \<in> abstract_normal_span"
  using W.scalar.S.m_closed[OF abstract_span_closed[OF assms(1)] abstract_span_closed[OF assms(2)]]
  by (simp only: abstract_normal_span_eq_carrier)

end

section \<open>Free Word Specializations\<close>

lemma concrete_scalar_hom:
  "op_scalar \<in> ring_hom (nc_type_ring :: 'k::field ring) linear_operator_ring"
  by (rule ring_hom_memI)
     (simp_all add: nc_type_ring_def linear_operator_ring_def free_op_scalar_add
         free_op_scalar_mult)

lemma concrete_central_scalar_ring:
  "central_scalar_ring (linear_operator_ring :: 'k::field poly_operator ring) op_scalar"
proof -
  have hom: "ring_hom_ring (nc_type_ring :: 'k ring) linear_operator_ring op_scalar"
    by (rule ring_hom_ringI2[OF nc_type_ring_is_ring linear_operator_ring_is_ring concrete_scalar_hom])
  show ?thesis
  proof (rule central_scalar_ring.intro[OF hom]; rule central_scalar_ring_axioms.intro)
    fix c z
    assume z: "z \<in> carrier (linear_operator_ring :: 'k poly_operator ring)"
    have lin: "poly_linear z" using z
      by (simp only: linear_operator_ring_def ring_record_simps mem_Collect_eq)
    show "monoid.mult linear_operator_ring (op_scalar c) z = monoid.mult linear_operator_ring z (op_scalar c)"
      by (simp only: linear_operator_ring_def ring_record_simps; rule op_scalar_central[OF lin])
  qed
qed

lemma concrete_free_word_evaluation:
  "free_word_evaluation (linear_operator_ring :: 'k::field poly_operator ring)
    op_scalar (\<lambda>b. if b then y_op else x_op)"
  unfolding free_word_evaluation_def free_word_evaluation_axioms_def
  using concrete_central_scalar_ring[where 'k='k]
  by (simp add: linear_operator_ring_def)

lemma abstract_free_word_evaluation:
  "free_word_evaluation (abstract_weyl_ring :: 'k::field weyl_free set ring)
    abstract_scalar (\<lambda>b. if b then abstract_Y else abstract_X)"
  unfolding free_word_evaluation_def free_word_evaluation_axioms_def
  using abstract_central_scalar_ring[where 'k='k] abstract_X_closed[where 'k='k]
    abstract_Y_closed[where 'k='k]
  by simp

text \<open>These identifications use the generic uniqueness theorem, rather
than extensional calculation of the finite sums.\<close>

theorem universal_free_eval_concrete:
  "universal_free_eval linear_operator_ring op_scalar (\<lambda>b. if b then y_op else x_op) =
    (evaluate_weyl_free :: 'k::field weyl_free \<Rightarrow> 'k poly_operator)"
proof -
  interpret E: free_word_evaluation "(linear_operator_ring :: 'k poly_operator ring)"
    op_scalar "\<lambda>b. if b then y_op else x_op"
    by (rule concrete_free_word_evaluation)
  show ?thesis
    by (rule sym; rule E.free_eval_unique[OF evaluate_weyl_free_ring_hom]) simp_all
qed

theorem universal_free_eval_abstract:
  "universal_free_eval abstract_weyl_ring abstract_scalar (\<lambda>b. if b then abstract_Y else abstract_X) =
    (abstract_mk :: 'k::field weyl_free \<Rightarrow> 'k weyl_free set)"
proof -
  interpret E: free_word_evaluation "(abstract_weyl_ring :: 'k weyl_free set ring)"
    abstract_scalar "\<lambda>b. if b then abstract_Y else abstract_X"
    by (rule abstract_free_word_evaluation)
  show ?thesis
    by (rule sym; rule E.free_eval_unique[OF abstract_mk_ring_hom])
       (simp_all only: abstract_scalar_def abstract_X_def abstract_Y_def if_True if_False)
qed

corollary concrete_free_universal_property:
  "\<exists>!h :: 'k::field weyl_free \<Rightarrow> 'k poly_operator.
    h \<in> ring_hom free_ring linear_operator_ring \<and> (\<forall>c. h (free_scalar c) = op_scalar c) \<and>
    h free_X = x_op \<and> h free_Y = y_op"
  using free_word_evaluation.free_universal_property[OF concrete_free_word_evaluation[where 'k='k]]
  by (simp only: if_True if_False)

corollary abstract_free_universal_property:
  "\<exists>!h :: 'k::field weyl_free \<Rightarrow> 'k weyl_free set.
    h \<in> ring_hom free_ring abstract_weyl_ring \<and> (\<forall>c. h (free_scalar c) = abstract_scalar c) \<and>
    h free_X = abstract_X \<and> h free_Y = abstract_Y"
  using free_word_evaluation.free_universal_property[OF abstract_free_word_evaluation[where 'k='k]]
  by (simp only: if_True if_False)

section \<open>Abstract Finite Coordinates\<close>

definition abstract_finite_normal_sum :: "(nat \<times> nat) set \<Rightarrow>
    (nat \<times> nat \<Rightarrow> 'k::field) \<Rightarrow> 'k weyl_free set" where
  "abstract_finite_normal_sum S c = central_lcomb abstract_weyl_ring abstract_scalar
    (\<lambda>u. abstract_normal_monomial (fst u) (snd u)) S c"
definition abstract_normal_ordered_sum :: "(nat \<times> nat \<Rightarrow> 'k::field) \<Rightarrow> 'k weyl_free set" where
  "abstract_normal_ordered_sum c = abstract_finite_normal_sum {u. c u \<noteq> 0} c"

fun abstract_normal_list :: "((nat \<times> nat) \<times> 'k::field) list \<Rightarrow> 'k weyl_free set" where
  "abstract_normal_list [] = ring.zero abstract_weyl_ring"
| "abstract_normal_list (t#ts) = ring.add abstract_weyl_ring
    (monoid.mult abstract_weyl_ring (abstract_scalar (snd t))
      (abstract_normal_monomial (fst (fst t)) (snd (fst t)))) (abstract_normal_list ts)"

context abstract_normal_arithmetic
begin

lemma normal_basis_closed:
  "(\<lambda>u. abstract_normal_monomial (fst u) (snd u)) \<in> S \<rightarrow> carrier Q"
  by (auto simp only: Pi_def intro: abstract_normal_monomial_closed)
lemma abstract_normal_sum_closed:
  "abstract_finite_normal_sum S c \<in> carrier Q"
  unfolding abstract_finite_normal_sum_def by (rule W.lcomb_closed[OF normal_basis_closed])
lemma abstract_normal_sum_empty:
  "(abstract_finite_normal_sum {} c :: 'k weyl_free set) = q0"
  by (simp only: abstract_finite_normal_sum_def W.lcomb_empty)
lemma abstract_normal_sum_insert:
  assumes "finite S" "u \<notin> S"
  shows "abstract_finite_normal_sum (insert u S) c =
    qa (qm (abstract_scalar (c u)) (abstract_normal_monomial (fst u) (snd u)))
      (abstract_finite_normal_sum S c)"
  unfolding abstract_finite_normal_sum_def
  by (rule W.lcomb_insert[OF assms normal_basis_closed])
lemma abstract_normal_sum_zero:
  "(abstract_finite_normal_sum S (\<lambda>_. 0) :: 'k weyl_free set) = q0"
  unfolding abstract_finite_normal_sum_def by (rule W.lcomb_zero[OF normal_basis_closed])
lemma abstract_normal_sum_add:
  "abstract_finite_normal_sum S (\<lambda>u. c u+d u) =
    qa (abstract_finite_normal_sum S c) (abstract_finite_normal_sum S d)"
  unfolding abstract_finite_normal_sum_def by (rule W.lcomb_add[OF normal_basis_closed])
lemma abstract_normal_sum_single:
  assumes "finite S" "u \<in> S"
  shows "abstract_finite_normal_sum S (\<lambda>v. if v=u then c else 0) =
    qm (abstract_scalar c) (abstract_normal_monomial (fst u) (snd u))"
  unfolding abstract_finite_normal_sum_def
  by (rule W.lcomb_single[OF assms(2,1) normal_basis_closed])
lemma abstract_normal_sum_restrict:
  assumes "finite S" "{u. c u \<noteq> 0} \<subseteq> S"
  shows "abstract_finite_normal_sum S c = (abstract_normal_ordered_sum c :: 'k weyl_free set)"
  unfolding abstract_finite_normal_sum_def abstract_normal_ordered_sum_def
  by (rule W.lcomb_restrict_support[OF assms(1) normal_basis_closed assms(2)])

lemma abstract_list_closed:
  "abstract_normal_list ts \<in> carrier Q"
  by (induction ts) (auto intro: W.scalar.S.zero_closed W.scalar.S.a_closed
    W.scalar.S.m_closed W.scalar_closed abstract_normal_monomial_closed)
lemma abstract_list_append:
  "abstract_normal_list (ts@us) = qa (abstract_normal_list ts) (abstract_normal_list us)"
  by (induction ts)
     (simp_all add: W.scalar.S.a_assoc abstract_list_closed abstract_normal_monomial_closed
         W.scalar_closed)
lemma abstract_list_scale:
  "abstract_normal_list (map (\<lambda>t. (fst t, d * snd t)) ts) =
    qm (abstract_scalar d) (abstract_normal_list ts)"
  by (induction ts)
     (simp_all add: abstract_scalar_mult W.scalar.S.r_distr W.scalar.S.m_assoc
       abstract_list_closed abstract_normal_monomial_closed W.scalar_closed)

lemma abstract_span_has_list:
  "z \<in> (abstract_normal_span :: 'k weyl_free set set) \<Longrightarrow> \<exists>ts. abstract_normal_list ts = z"
proof (induction rule: abstract_normal_span.induct)
  case (monomial i j)
  show ?case by (rule exI[of _ "[((i,j),1)]"])
    (simp add: abstract_scalar_one abstract_normal_monomial_closed)
next
  case zero show ?case by (rule exI[of _ "[]"]) (rule abstract_normal_list.simps(1))
next
  case (add z w)
  obtain ts where ts: "abstract_normal_list ts = z" using add.IH(1) by blast
  obtain us where us: "abstract_normal_list us = w" using add.IH(2) by blast
  show ?case by (rule exI[of _ "ts@us"]) (simp only: abstract_list_append ts us)
next
  case (scalar z c)
  obtain ts where ts: "abstract_normal_list ts = z" using scalar.IH by blast
  show ?case by (rule exI[of _ "map (\<lambda>t. (fst t, c * snd t)) ts"])
    (simp only: abstract_list_scale ts)
qed

lemma abstract_list_as_finite_sum:
  assumes fin: "finite S" and keys: "fst ` set ts \<subseteq> S"
  shows "abstract_normal_list ts = (abstract_finite_normal_sum S (normal_list_coeff ts) :: 'k weyl_free set)"
  using keys
proof (induction ts)
  case Nil
  have nil_coeff: "normal_list_coeff [] = (\<lambda>_ :: nat \<times> nat. (0 :: 'k))"
    by (rule ext) (rule normal_list_coeff_Nil)
  show ?case by (simp only: abstract_normal_list.simps nil_coeff abstract_normal_sum_zero)
next
  case (Cons t ts)
  have key: "fst t \<in> S" and tail: "fst ` set ts \<subseteq> S" using Cons.prems by auto
  have coords: "normal_list_coeff (t#ts) =
    (\<lambda>u. (if u=fst t then snd t else 0) + normal_list_coeff ts u)"
    by (rule ext) (simp only: normal_list_coeff_Cons eq_commute)
  show ?case
    by (simp only: coords abstract_normal_sum_add abstract_normal_sum_single[OF fin key]
      abstract_normal_list.simps Cons.IH[OF tail])
qed

lemma abstract_exists_finite_coordinates:
  assumes "z \<in> carrier Q"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> abstract_normal_ordered_sum c = z"
proof -
  have "z \<in> abstract_normal_span" using assms by (simp only: abstract_normal_span_eq_carrier)
  then obtain ts where ts: "abstract_normal_list ts = z" using abstract_span_has_list by blast
  let ?c = "normal_list_coeff ts"
  let ?S = "fst ` set ts"
  have sub: "{u. ?c u \<noteq> 0} \<subseteq> ?S" by (auto dest: normal_list_coeff_outside)
  have fin: "finite {u. ?c u \<noteq> 0}" by (rule finite_subset[OF sub]) simp
  have list_rep: "abstract_normal_list ts = abstract_finite_normal_sum ?S ?c"
    by (rule abstract_list_as_finite_sum) simp_all
  have restriction: "abstract_finite_normal_sum ?S ?c = abstract_normal_ordered_sum ?c"
    by (rule abstract_normal_sum_restrict[OF _ sub]) simp
  have rep: "abstract_normal_ordered_sum ?c = z" using list_rep restriction ts by metis
  show ?thesis by (rule exI[of _ ?c]) (rule conjI[OF fin rep])
qed

end

lemma linear_operator_ring_power:
  "pow (linear_operator_ring :: 'k::field poly_operator ring) T n = (T ^^ n)"
  by (induction n)
     (simp_all only: nat_pow_0 nat_pow_Suc linear_operator_ring_def ring_record_simps
       funpow_0 funpow_Suc_right op_comp_def comp_def id_def)

context abstract_normal_arithmetic
begin

lemma abstract_evaluation_hom_context:
  "ring_hom_ring Q linear_operator_ring abstract_to_concrete"
  by (rule ring_hom_ringI2[OF abstract_weyl_ring_is_ring linear_operator_ring_is_ring
    abstract_to_concrete_ring_hom])
lemma abstract_evaluation_zero:
  "abstract_to_concrete q0 = (0 :: 'k poly_operator)"
  using ring_hom_zero[OF abstract_to_concrete_ring_hom abstract_weyl_ring_is_ring linear_operator_ring_is_ring]
  by (simp only: linear_operator_ring_def ring_record_simps)
lemma abstract_evaluation_add:
  assumes "z \<in> carrier Q" "w \<in> carrier Q"
  shows "abstract_to_concrete (qa z w) = abstract_to_concrete z + abstract_to_concrete w"
  using ring_hom_add[OF abstract_to_concrete_ring_hom assms]
  by (simp only: linear_operator_ring_def ring_record_simps)
lemma abstract_evaluation_scalar_action:
  assumes "z \<in> carrier Q"
  shows "abstract_to_concrete (qm (abstract_scalar c) z) = (\<lambda>p. smult c (abstract_to_concrete z p))"
  using ring_hom_mult[OF abstract_to_concrete_ring_hom quotient_scalar_closed assms]
  by (simp only: linear_operator_ring_def ring_record_simps abstract_to_concrete_scalar
      op_scalar_def op_comp_def)

lemma abstract_evaluation_normal_monomial:
  "abstract_to_concrete (abstract_normal_monomial i j :: 'k weyl_free set) = normal_monomial i j"
proof -
  have xp: "abstract_to_concrete (qpow qX i) = (x_op ^^ i)"
    using ring_hom_ring.hom_nat_pow[OF abstract_evaluation_hom_context quotient_X_closed, of i]
    by (simp only: abstract_to_concrete_X linear_operator_ring_power)
  have yp: "abstract_to_concrete (qpow qY j) = (y_op ^^ j)"
    using ring_hom_ring.hom_nat_pow[OF abstract_evaluation_hom_context quotient_Y_closed, of j]
    by (simp only: abstract_to_concrete_Y linear_operator_ring_power)
  show ?thesis
    unfolding abstract_normal_monomial_def
    using ring_hom_mult[OF abstract_to_concrete_ring_hom x_power_closed[of i] y_power_closed[of j]]
    by (simp only: xp yp linear_operator_ring_def ring_record_simps normal_monomial_def)
qed

lemma abstract_evaluation_finite_normal_sum:
  assumes "finite S"
  shows "abstract_to_concrete (abstract_finite_normal_sum S c :: 'k weyl_free set) = finite_normal_sum S c"
  using assms
proof (induction S)
  case empty show ?case
    by (simp only: abstract_normal_sum_empty abstract_evaluation_zero finite_normal_sum_empty)
next
  case (insert u S)
  have term_carrier:
    "qm (abstract_scalar (c u)) (abstract_normal_monomial (fst u) (snd u)) \<in> carrier Q"
    by (rule W.scalar.S.m_closed[OF W.scalar_closed abstract_normal_monomial_closed])
  show ?case
    by (simp only: abstract_normal_sum_insert[OF insert.hyps]
      abstract_evaluation_add[OF term_carrier abstract_normal_sum_closed]
      abstract_evaluation_scalar_action[OF abstract_normal_monomial_closed]
      abstract_evaluation_normal_monomial insert.IH finite_normal_sum_insert[OF insert.hyps])
qed

lemma abstract_evaluation_normal_ordered_sum:
  assumes "finite {u. c u \<noteq> 0}"
  shows "abstract_to_concrete (abstract_normal_ordered_sum c :: 'k weyl_free set) =
    finite_normal_sum {u. c u \<noteq> 0} c"
  unfolding abstract_normal_ordered_sum_def
    by (rule abstract_evaluation_finite_normal_sum[OF assms])

end

end
