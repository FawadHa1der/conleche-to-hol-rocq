(** Raw names of prefix binders follow from the actual generated type
    check, even after each binder is closed at its own source depth. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax OpenTyping FlatTeleAcc ReadNameSupport ResolvedBlockValues.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorNameSupport.
Theorem fields:forall fs dep env,
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields dep fs)->
  Forall(fun e=>ReadNameSupport.resolves env e=true)fs.
Proof.
  induction fs;intros dep env support;[constructor|constructor].
  - pose proof(support(OpenTyping.readAt dep a)(or_introl eq_refl))as name.
    unfold OpenTyping.readAt in name;rewrite ReadNameSupport.close in name;exact name.
  - apply(IHfs(S dep)env);intros e member;exact(support e(or_intror member)).
Qed.
Theorem selected:forall fs dep env i ty,
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields dep fs)->
  nth_error fs i=Some ty->ReadNameSupport.resolves env ty=true.
Proof.
  intros fs dep env i ty support selected.
  exact(proj1(Forall_forall _ _)(fields fs dep env support)ty(nth_error_In _ _ selected)).
Qed.
End GeneratedMinorNameSupport.
Print Assumptions GeneratedMinorNameSupport.selected.
