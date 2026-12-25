(* Distributed under the terms of the MIT license. *)
(** A universe raise into a function returning data can be checked by
    conversion alone. This is useful for higher-order runtime inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICConversionChain PCUICAlphaAdmissible PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICResultClassification.
From MetaRocq.SafeChecker Require Import PCUICRaiseLift.

Fixpoint returns_data (A : term) : bool :=
  match A with
  | tInd _ _ _ => true
  | tProd _ _ _ _ B => returns_data B
  | _ => false
  end.

Section Domains.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
    (cmp : DeclarativeComparisonInjectivity Σ).

Lemma data_not_arity A : forall Γ r P s b,
  returns_data A = true -> Σ ⨾ Γ ⊢ A : tSort r ->
  arity_concl P = Some s -> Chain Σ Γ A (arity_up P b) -> False.
Proof.
  induction A; intros Γ r P z b data sorted ar ch; try discriminate data;
    destruct P; cbn [arity_concl] in ar; try discriminate ar; cbn [arity_up] in ch.
  - exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm inj sorted ch).
  - destruct (inversion_tProd sorted) as [_ cod].
    exact (IHA2 _ _ _ _ _ data cod ar (chain_product_codomains wfΣ norm inj sorted ch)).
  - destruct (chain_target_sorted_any wfΣ ch _ sorted) as [sz hu].
    destruct (sort_agreement (chain_ctor_agree wfΣ norm inj sorted hu
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _)
      eq_refl eq_refl ch)) as [? impossible]. discriminate.
  - exact (chain_ind_prod_absurd wfΣ norm inj sorted ch).
Qed.

Lemma raise_data_chain {Γ X A r s} :
  Σ ⨾ Γ ⊢ X : tSort r -> Σ ⨾ Γ ⊢ A : tSort s ->
  returns_data A = true -> Raise Σ Γ X A -> Chain Σ Γ X A.
Proof.
  intros hx ha data lift.
  destruct (raise_lift_form wfΣ norm inj cmp lift _ _ hx ha)
    as [ch|[P [a [b [sp [ar [_ [_ [_ [_ [_ last]]]]]]]]]]].
  - exact ch.
  - exact (False_rect _ (data_not_arity _ _ _ _ _ _ data ha ar (chain_sym last))).
Qed.
End Domains.
