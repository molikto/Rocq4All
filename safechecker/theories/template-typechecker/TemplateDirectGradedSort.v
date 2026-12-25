(* Distributed under the terms of the MIT license. *)
(** Permit cumulative checking of an already usage-checked type code. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedArguments.
From MetaRocq.PCUIC Require Import PCUICArityRaise.
Set Default Goal Selector "!".

Definition check_runtime_sort declarations universes
    `{backend : template_split_driver declarations universes} Γ B A :=
  direct_bind (direct_sort declarations universes Γ (p_ret (Some B))) (fun r =>
    direct_check declarations universes Γ (p_ret (Some (T.tSort r))) A).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma check_runtime_sort_correct {Γ t X A s}
    (typed : graded_typing Σ Γ MMany t X)
    (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists result, check_runtime_sort declarations universes (trans_local Γ) (trans X) (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ u, graded_typing Σ Γ MMany u A * (trans u = trans t) ∥
    end.
Proof.
  pose (P u := usage Σ (context_grades Γ) MMany u = true).
  destruct (direct_sort_correct_with wfΣ hInj hNorm hComparison translated conversion
    Γ (trans t) (p_ret (Some (trans X))) P
    ltac:(exists (Some (trans X)); split; [apply hasdef_ret|];
      apply sq; exists t, X; exact (((typed.1, eq_refl), eq_refl), typed.2)))
    as [[r|] [run sound]].
  2: { exists None. split; [exact (direct_bind_none _ _ run)|exact I]. }
  destruct sound as [[u [[hu et] use]]].
  pose proof (sr := type_Sort Σ Γ r (typing_wf_local hu) (typing_wf_sort wfΣ hu)).
  destruct (@direct_model_conv_total cf gc pc pst Σ declarations backend conversion
    _ _ _ _ _ sr sorted) as [[plan|] compared].
  - exists (Some tt). split.
    + eapply direct_bind_some; [exact run|]. unfold direct_check.
      eapply direct_bind_some; [apply hasdef_ret|].
      eapply direct_bind_some; [exact compared|apply hasdef_ret].
    + destruct (@direct_model_conv_sound cf gc pc pst Σ declarations backend conversion
        _ _ _ _ _ _ sr sorted compared) as [_ [raised]].
      destruct (raise_from_sort wfΣ hNorm hInj (typing_wf_local hu) (typing_wf_sort wfΣ hu) raised)
        as [b [ch [wb le]]].
      apply sq. exists (tUp r b u). split; [|exact et]. split; [|exact use].
      exact (chain_retype wfΣ ch (type_Up Σ Γ u r b hu wb le)).
  - exists None. split; [|exact I]. eapply direct_bind_some; [exact run|]. unfold direct_check.
    eapply direct_bind_some; [apply hasdef_ret|].
    eapply direct_bind_some; [exact compared|apply hasdef_ret].
Qed.
End Correctness.
