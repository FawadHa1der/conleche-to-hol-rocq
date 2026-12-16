(** The only worker writer for the literal table is lit_push. The
    successful prefix appends kind zero; the optional slot growth never
    changes the literal count or records. The persistent arm is covered
    here as well, without requiring that it actually be reached. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaAppendFields AguaLArenaAppendReads
  AguaLArenaAppendOtherCount AguaLArenaAppendRecordRoom
  AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushCode
  AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLPendingReadTables AguaLPendingWorkerLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaAppendFields AguaLArenaAppendReads
  AguaLArenaAppendOtherCount AguaLArenaAppendRecordRoom
  AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushCode
  AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLPendingReadTables AguaLPendingWorkerLeaves.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralTags.
Local Notation P := AguaCheckerSourceProgram.
Local Notation L := (constructorSchema CLit).
Definition first es :=
  match es with Const w :: _ => X64Words.eqb w (W 0) || X64Words.eqb w (W 1) | _ => false end.
Definition rules := PolicyFor 2 (W 3) (fun _ => false) (String.eqb "lit_push") (fun _ es => first es).
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Lemma code : lookup P "lit_push" = Some (completeLiteralPush (W 0)).
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Definition Keeps m t := Legal m (W 1) -> Legal t (W 1).
Lemma quiet m t : Still rules m t -> Keeps m t.
Proof.
  intros [Count Array] Good i Live.
  change (count L t (W 1) = count L m (W 1)) in Count. rewrite Count in Live.
  specialize (Good _ Live). unfold field,readWord. rewrite (Array (tierA (recordArray L) (W 1)) eq_refl).
  exact Good.
Qed.
Lemma chain m t u : Keeps m t -> Keeps t u -> Keeps m u.
Proof. intros A B H. exact (B (A H)). Qed.
Lemma persistent m x y z j :
  Keeps m (appendRecord L m (W 0) [W 0;x;y;z] j (count L m (W 0)) z).
Proof.
  intros Good i Live.
  rewrite (append_count_other L m (W 0) (W 1) [W 0;x;y;z] j (count L m (W 0)) z (constructor_schema_wf CLit)
    eq_refl eq_refl ltac:(discriminate)) in Live.
  specialize (Good _ Live). unfold field,readWord. rewrite append_array_frame by discriminate.
  exact Good.
Qed.
Lemma scratch m x y z j :
  PushRoom L m (W 1) ->
  Keeps m (appendRecord L m (W 1) [W 0;x;y;z] j (count L m (W 1)) z).
Proof.
  intros Room Good i Live.
  assert (Cap : U (count L m (W 1)) < 67108864) by exact (proj1 Room).
  assert (Upper : U i <= U (count L m (W 1))).
  { unfold count at 1 in Live.
    rewrite (append_control L m (W 1) [W 0;x;y;z] j (count L m (W 1)) z (add (countAddress L) (W 1)) (constructor_schema_wf CLit) eq_refl),
      X64Words.eqb_refl in Live.
    cbn [andb] in Live. destruct (bound (add (countAddress L) (W 1)) (words m (tier0 1))).
    - rewrite add_unsigned in Live. change (U (W 1)) with 1 in Live.
      rewrite Z.mod_small in Live by (pose proof (U_range (count L m (W 1))); unfold wordModulus;lia).
      lia.
    - change (U i < U (count L m (W 1))) in Live. lia. }
  destruct (Z.eq_dec (U i) (U (count L m (W 1)))) as [Same|Other].
  - apply U_injective in Same. subst i. left.
    rewrite (append_complete_field L m (W 1) [W 0;x;y;z] j z (W 0) (constructor_schema_wf CLit) Room
      ltac:(reflexivity) ltac:(reflexivity)). reflexivity.
  - rewrite (append_field_old L m (W 1) (W 1) [W 0;x;y;z] j (count L m (W 1)) z i (W 0) (constructor_schema_wf CLit)
      eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(reflexivity)
      ltac:(change (4 <= 4);lia) ltac:(right;congruence)).
    apply Good. lia.
Qed.

Definition tail := Seq (Ite literalGrowCondition (mapS (lvF 6) (growCode 3 Fingerprint)) Skip)
  (Return [Var 5]).
Lemma tail_safe a : a = 1%nat \/ a = 2%nat -> arraySafeb a (fun _ => false) tail = true.
Proof. intros [ -> | -> ]; vm_compute; reflexivity. Qed.
Lemma growth k s r t : step P (exec P k) tail s = Ok (r,t) -> Keeps (heap s) (heap t).
Proof.
  intro Run. assert (Same : forall a, a = 1%nat \/ a = 2%nat ->
    ArrayPreserved a s t).
  { intros a Limit. exact (exec_array_preserved a (fun _ => false) P (Datatypes.S k)
      ltac:(intros f fd Impossible;discriminate) tail s r t (tail_safe a Limit) Run). }
  apply quiet. split.
  - unfold readWord. rewrite (Same 1%nat (or_introl eq_refl) (tier0 1) eq_refl). reflexivity.
  - exact (Same 2%nat (or_intror eq_refl)).
Qed.
Lemma actual k args s vs t :
  (localsInit args 0 = W 0 \/ localsInit args 0 = W 1) ->
  invoke P (exec P k) "lit_push" args s = Ok (vs,t) -> Keeps (heap s) (heap t).
Proof.
  intros Tier Run. destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as [r [u [Body [_ Last]]]].
  subst t. destruct k as [|k]; [discriminate|].
  set (start := State (heap s) (localsInit args)).
  change (step P (exec P k) (literalPushHead (literalPushInsert (W 0) tail)) start = Ok (r,u)) in Body.
  destruct (literal_push_prefix _ _ _ _ _ _ _ Body) as (mid & Equal & _ & _ & Room & End).
  refine (chain (heap s) (heap mid) (heap u) _ (growth _ _ _ _ End)). rewrite Equal.
  change (locals start 0 = W 0 \/ locals start 0 = W 1) in Tier.
  destruct Tier as [Zero|One].
  - rewrite Zero. apply persistent.
  - rewrite One in Room |- *. apply scratch. exact Room.
Qed.
Lemma tier_arg es s args : first es = true -> evalArgs es s = Ok args ->
  localsInit args 0 = W 0 \/ localsInit args 0 = W 1.
Proof.
  intros Safe Run. destruct es as [|e es]; [discriminate|]. destruct e; try discriminate Safe.
  cbn [first] in Safe. cbn [evalArgs evalE bind] in Run.
  destruct (evalArgs es s); [|discriminate]. injection Run as Same. subst args.
  apply orb_true_iff in Safe as [Zero|One]; [left|right]; now apply X64Words.eqb_spec.
Qed.
Lemma leaves : Leaves rules Keeps.
Proof.
  intros k f es args s vs t Leaf Allowed Args Run. change (String.eqb "lit_push" f = true) in Leaf.
  apply String.eqb_eq in Leaf. subst f. exact (actual _ _ _ _ _ (tier_arg _ _ _ Allowed Args) Run).
Qed.
Theorem worker k v g s vs t :
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) -> Keeps (heap s) (heap t).
Proof.
  exact (effect rules Keeps checked quiet chain leaves k "check_value_group" [v;g] s vs t eq_refl).
Qed.
End AguaLPendingLiteralTags.
Print Assumptions AguaLPendingLiteralTags.actual AguaLPendingLiteralTags.worker.
