(** The complete record frontend connected to the constructed-foundation
    checker. Scanner correspondence and checker feature coverage are separate
    obligations; these theorems establish this actual pipeline's safety. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Denotes Semantics Frontend ExportC MainTheorem CoreBridge.
Import ListNotations.
Module ExportCapstone.
Inductive PipelineFailure := FrontendFailure (reason : ExportC.Failure)
  | CheckerFailure (reason : KernelError).
Definition runPipeline (chunks : list ByteArray) : PipelineFailure + Env :=
  match builtinPreludeE with
  | inl e => inl (CheckerFailure e)
  | inr (prelude,pins) =>
    match ExportC.parseChunks chunks with
    | inl e => inl (FrontendFailure e)
    | inr st => match preparePrelude prelude (st_decls st) with
      | inl e => inl (CheckerFailure e)
      | inr all => match checkDecls ModeVerified pins all with
        | inl e => inl (CheckerFailure e) | inr env => inr env end
      end
    end
  end.
Section Capstones.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Theorem full_frontend_model_exists : forall chunks env,
  runPipeline chunks = inr env -> inhabited (@Model V (fromCore C M H) env).
Proof.
  intros chunks env Hrun. unfold runPipeline in Hrun.
  destruct builtinPreludeE as [err|[prelude pins]]; [discriminate|].
  destruct (ExportC.parseChunks chunks) as [err|st]; [discriminate|].
  destruct (preparePrelude prelude (st_decls st)) as [err|all]; [discriminate|].
  destruct (checkDecls ModeVerified pins all) as [err|env'] eqn:E; [discriminate|].
  inversion Hrun; subst. eapply (@model_exists V C M H); eauto.
Qed.
Theorem full_frontend_no_False : forall chunks,
  ExportC.ChunksHaveFalseRecords chunks -> exists e, runPipeline chunks = inl e.
Proof.
  intros chunks Hfalse. unfold runPipeline.
  destruct builtinPreludeE as [err|[prelude pins]]; [eauto|].
  destruct (ExportC.parseChunks chunks) as [err|st] eqn:Hp; [eauto|].
  destruct (preparePrelude prelude (st_decls st)) as [err|all] eqn:Hprep; [eauto|].
  destruct (checkDecls ModeVerified pins all) as [err|env] eqn:Hchk; [eauto|].
  exfalso. destruct (ExportC.parseChunks_hasFalse Hfalse Hp) as [n [v Hin]].
  pose proof (mem_preparePrelude prelude (st_decls st) all
    (DeclThm (mkConstantVal n [] (EConst falseName [])) v) Hprep (or_intror Hin)) as Hmem.
  exact (@no_False_theorem_accepted V C M H pins all env n [] v Hmem Hchk).
Qed.
End Capstones.
End ExportCapstone.
Print Assumptions ExportCapstone.full_frontend_model_exists.
Print Assumptions ExportCapstone.full_frontend_no_False.
