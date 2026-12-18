(** One input language for untyped or typed conversion, checking,
    and well-formedness. All variants validate the local context. *)
From Joint Require Export StrengthPure.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Request : Type :=
| CheckContext
| CheckTerm (x : VExpr)
| CheckType (T : VExpr)
| CheckAt (x T : VExpr)
| Convert (x y : VExpr)
| ConvertAt (x y T : VExpr).

Definition requested E U G q :=
  match q with
  | CheckContext => True
  | CheckTerm x => VExprWF E U G x
  | CheckType T => VIsType E U G T
  | CheckAt x T => VHasType E U G x T
  | Convert x y => VIsDefEqU E U G x y
  | ConvertAt x y T => VIsDefEq E U G x y T
  end.

Definition requestRun ds n U G q :=
  match q with
  | CheckContext => pureCtxRun ds n U G
  | CheckTerm x => pureTermRun ds n U G x
  | CheckType T => pureTypeRun ds n U G T
  | CheckAt x T => pureCheckRun ds n U G x T
  | Convert x y => pureRun ds n U G x y
  | ConvertAt x y T => pureDefEqRun ds n U G x y T
  end.

Lemma requestRun_stable {ds n m U G q} :
  n <= m -> Above (requestRun ds n U G q) (requestRun ds m U G q).
Proof.
  destruct q; intros le b h; exact (pureRun_mono h le).
Qed.

Lemma requestRun_complete {E ds U G q} :
  PureHistory E ds ->
  Settles (fun n => requestRun ds n U G q) (VCtxWF E U G /\ requested E U G q).
Proof.
  intro hist. destruct q.
  - apply (settles_iff (@pureCtxRun_complete E ds U G hist)). cbn [requested]. tauto.
  - exact (pureTermRun_complete hist).
  - exact (pureTypeRun_complete hist).
  - exact (pureCheckRun_complete hist).
  - exact (pureRun_complete hist).
  - exact (pureDefEqRun_complete hist).
Qed.

Print Assumptions requestRun_stable.
Print Assumptions requestRun_complete.
