(** Compute one raw query in the empty environment from a history of
    pure declarations. A failed scope or instance check refutes the
    original judgment. All other checks may be deferred until the end. *)
From Stdlib Require Import Bool.
From Joint Require Export StratTrace StratScope.
From Joint Require Import Injectivity StrengthRawDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record RawQuery := query {
  query_ctx : list VExpr;
  query_left : VExpr;
  query_right : VExpr
}.

Definition lowerConstant cv U G x y : option RawQuery :=
  let c := vcv_name cv in let ci := vcv_const cv in
  let M := visible c G x y in
  if scopedQuery U G x y && validInstances ci U M then
    Some (query (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y))
  else None.

Definition lowerDefinition dv U G x y : option RawQuery :=
  let f := vunfold_const (vdv_name dv) (vdv_value dv) in
  if validInstances (vdv_to_constant dv) U (visible (vdv_name dv) G x y) then
    Some (query (map f G) (f x) (f y))
  else None.

Definition lowerOne d U G x y :=
  match d with
  | VDAxiom cv => lowerConstant cv U G x y
  | VDDef dv => lowerDefinition dv U G x y
  | VDOpaque dv => lowerConstant (vdv_const dv) U G x y
  | VDExample _ => Some (query G x y)
  | _ => None
  end.

Fixpoint lowerHistory (ds : list VDecl) U G x y :=
  match ds with
  | [] => Some (query G x y)
  | d :: rest =>
    match lowerOne d U G x y with
    | Some (query D p q) => lowerHistory rest U D p q
    | None => None
    end
  end.

Definition validQuery E U (q : option RawQuery) :=
  match q with
  | Some (query D p r) => VCtxWF E U D /\ VIsDefEqU E U D p r
  | None => False
  end.

Lemma guarded_query E U (b : bool) Q G x y :
  (b = true <-> Q) ->
  (validQuery E U (if b then Some (query G x y) else None) <->
   Q /\ VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  intros h. rewrite <- h. destruct b; cbn [validQuery].
  - split; [intro eq; now split|tauto].
  - split; [tauto|intros [bad _];discriminate].
Qed.

Lemma lowerConstant_correct {E F cv U G x y} :
  VEnvPureWF E -> VConstantWF E (vcv_const cv) ->
  venv_add_const E (vcv_name cv) (vcv_const cv) = Some F ->
  (validQuery E U (lowerConstant cv U G x y) <-> VCtxWF F U G /\ VIsDefEqU F U G x y).
Proof.
  intros pure ct add. unfold lowerConstant.
  rewrite (@guarded_query _ _ _ _ _ _ _ (andb_true_iff _ _)).
  rewrite scopedQuery_iff, validInstances_iff.
  exact (@erase_raw_convert E (vcv_name cv) (vcv_const cv) F
      (VEnvPureWF_wf pure) (pure_injectivity pure) ct add U G x y).
Qed.

Lemma lowerDefinition_correct {E F dv U G x y} :
  VEnvPureWF E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  let M := venv_add_defeq F (vdef_to_defeq dv) in
  (validQuery E U (lowerDefinition dv U G x y) <->
   VCtxWF M U G /\ VIsDefEqU M U G x y).
Proof.
  intros pure ct add M. unfold lowerDefinition.
  rewrite (@guarded_query _ _ _ _ _ _ _ (validInstances_iff _ _ _)).
  exact (@delta_raw_convert E F dv U G x y
    (VEnvPureWF_wf pure) (pure_injectivity pure) ct add).
Qed.

Lemma lowerHistory_cons {E ds d U G x y} :
  (forall D p q, validQuery venv_empty U (lowerHistory ds U D p q) <->
    VCtxWF E U D /\ VIsDefEqU E U D p q) ->
  (validQuery venv_empty U (lowerHistory (d :: ds) U G x y) <->
   validQuery E U (lowerOne d U G x y)).
Proof.
  intro ih. cbn [lowerHistory]. destruct (lowerOne d U G x y) as [[D p q]|].
  - exact (ih _ _ _).
  - reflexivity.
Qed.

Theorem lowerHistory_correct {E ds U G x y} :
  PureHistory E ds ->
  (validQuery venv_empty U (lowerHistory ds U G x y) <->
   VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  intro tr. revert G x y.
  induction tr as [|E ds cv F tr ih ct add|E ds dv F tr ih ct add|
    E ds dv F tr ih ct add|E ds dv tr ih ct]; intros G x y.
  - reflexivity.
  - rewrite (lowerHistory_cons ih).
    exact (@lowerConstant_correct E F cv U G x y (history_pure tr) ct add).
  - rewrite (lowerHistory_cons ih).
    exact (@lowerDefinition_correct E F dv U G x y (history_pure tr) ct add).
  - rewrite (lowerHistory_cons ih).
    pose proof (history_pure tr) as pure.
    exact (@lowerConstant_correct E F (vdv_const dv) U G x y pure
      (VDefValWF_to_VConstantWF (VEnvPureWF_wf pure) ct) add).
  - exact (ih G x y).
Qed.

Print Assumptions lowerConstant_correct.
Print Assumptions lowerDefinition_correct.
Print Assumptions lowerHistory_correct.
