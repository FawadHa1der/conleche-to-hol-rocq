(** An optional replacement for [lowerHistory]. Its output preserves
    the full raw conversion judgment and all original scope guards,
    while inserting at most one local variable per semantic instance
    of a fresh declaration. *)
From Stdlib Require Import Bool.
From Joint Require Export StratPackErase StratTraceLower.
From Joint Require Import Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition packedConstant cv U G x y : option RawQuery :=
  let c := vcv_name cv in let ci := vcv_const cv in
  let N := visible c G x y in
  if scopedQuery U G x y && validInstances ci U N then
    let M := pack N in
    Some (query (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y))
  else None.

Definition packedOne d U G x y :=
  match d with
  | VDAxiom cv => packedConstant cv U G x y
  | VDOpaque dv => packedConstant (vdv_const dv) U G x y
  | _ => lowerOne d U G x y
  end.

Fixpoint packedHistory (ds : list VDecl) U G x y :=
  match ds with
  | [] => Some (query G x y)
  | d :: rest =>
    match packedOne d U G x y with
    | Some (query D p q) => packedHistory rest U D p q
    | None => None
    end
  end.

Lemma packedConstant_correct {E F cv U G x y} :
  VEnvPureWF E -> VConstantWF E (vcv_const cv) ->
  venv_add_const E (vcv_name cv) (vcv_const cv) = Some F ->
  (validQuery E U (packedConstant cv U G x y) <-> VCtxWF F U G /\ VIsDefEqU F U G x y).
Proof.
  intros pure ct add. unfold packedConstant.
  rewrite (@guarded_query _ _ _ _ _ _ _ (andb_true_iff _ _)).
  rewrite scopedQuery_iff, validInstances_iff.
  exact (@packed_convert E F (vcv_name cv) (vcv_const cv) U G x y
      (VEnvPureWF_wf pure) (pure_injectivity pure) ct add).
Qed.

Lemma packedHistory_cons {E ds d U G x y} :
  (forall D p q, validQuery venv_empty U (packedHistory ds U D p q) <->
    VCtxWF E U D /\ VIsDefEqU E U D p q) ->
  (validQuery venv_empty U (packedHistory (d :: ds) U G x y) <->
   validQuery E U (packedOne d U G x y)).
Proof.
  intro ih. cbn [packedHistory]. destruct (packedOne d U G x y) as [[D p q]|].
  - exact (ih _ _ _).
  - reflexivity.
Qed.

Theorem packedHistory_correct {E ds U G x y} :
  PureHistory E ds ->
  (validQuery venv_empty U (packedHistory ds U G x y) <->
   VCtxWF E U G /\ VIsDefEqU E U G x y).
Proof.
  intro tr. revert G x y.
  induction tr as [|E ds cv F tr ih ct add|E ds dv F tr ih ct add|
    E ds dv F tr ih ct add|E ds dv tr ih ct]; intros G x y.
  - reflexivity.
  - rewrite (packedHistory_cons ih).
    exact (@packedConstant_correct E F cv U G x y (history_pure tr) ct add).
  - rewrite (packedHistory_cons ih).
    exact (@lowerDefinition_correct E F dv U G x y (history_pure tr) ct add).
  - rewrite (packedHistory_cons ih).
    pose proof (history_pure tr) as pure.
    exact (@packedConstant_correct E F (vdv_const dv) U G x y pure
      (VDefValWF_to_VConstantWF (VEnvPureWF_wf pure) ct) add).
  - exact (ih G x y).
Qed.

Theorem packedHistory_equivalent {E ds U G x y} :
  PureHistory E ds ->
  (validQuery venv_empty U (packedHistory ds U G x y) <->
   validQuery venv_empty U (lowerHistory ds U G x y)).
Proof.
  intro tr. rewrite (packedHistory_correct tr), (lowerHistory_correct tr). reflexivity.
Qed.

Lemma packedConstant_cost {cv U G x y D p q} :
  packedConstant cv U G x y = Some (query D p q) ->
  length D = length G + length (pack (visible (vcv_name cv) G x y)).
Proof.
  unfold packedConstant. destruct (_ && _); [|discriminate].
  intro run. injection run as <- <- <-. unfold erase_at_ctx, ac_cbot.
  now rewrite length_app, erase_c_ctx_length, length_map.
Qed.

Lemma packedConstant_le {cv U G x y D p q D' p' q'} :
  packedConstant cv U G x y = Some (query D p q) ->
  lowerConstant cv U G x y = Some (query D' p' q') ->
  length D <= length D'.
Proof.
  intros low old. rewrite (packedConstant_cost low).
  unfold lowerConstant in old. destruct (_ && _) in old; [|discriminate].
  injection old as <- <- <-. unfold erase_at_ctx, ac_cbot.
  rewrite length_app, erase_c_ctx_length, length_map.
  now apply Nat.add_le_mono_l, pack_length.
Qed.

Print Assumptions packedHistory_correct.
Print Assumptions packedHistory_equivalent.
Print Assumptions packedConstant_cost.
Print Assumptions packedConstant_le.
