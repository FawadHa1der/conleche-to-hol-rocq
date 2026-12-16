(** Both nat_shl and nat_shr may publish without a trim. Their actual
    arity matters in precisely those branches, where the fifth-index
    local retains the initialization value zero. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLRuntimeSequenceControl
  AguaLPendingPoolShift AguaLPendingSliceSingle AguaLPendingSliceDirect
  AguaLPendingSliceGuards AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLRuntimeSequenceControl
  AguaLPendingPoolShift AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceShift.
Local Notation P := AguaCheckerSourceProgram.
Definition shiftLeft a b c := Seq (Seq (Seq a (Assign 8 (Const (W 0)))) b) c.
Lemma leftShape : exists a b c, body AguaCheckerSourceFn1114 = leftCode a b c /\
  protected saved (shiftLeft a b c) = true.
Proof.
  cbn [body AguaCheckerSourceFn1114]. unfold leftCode,init,amount,guard,room,leftLoop,trimCall,total,AguaLPendingPoolShift.publish.
  do 3 eexists. split;reflexivity.
Qed.
Lemma rightShape : exists a, body AguaCheckerSourceFn1116 = rightCode a /\
  protected saved a = true.
Proof.
  cbn [body AguaCheckerSourceFn1116]. unfold rightCode,init,amount,guard,room,rightLoop,trimCall,total,AguaLPendingPoolShift.publish.
  eexists. split;reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke ld64 W U add sub set64 len64 bound X64Words.eqb.
Lemma leftRoom m n p :
  U n < U (free m) -> U p <= U (sub (sub (free m) n) (W 1)) ->
  U (add (add p n) (W 1)) <= U (free m).
Proof.
  intros First Second. pose proof (U_range (free m)). pose proof (U_range n). pose proof (U_range p).
  rewrite !sub_unsigned,one_unsigned in Second.
  rewrite (Z.mod_small (U (free m) - U n)) in Second by lia.
  rewrite Z.mod_small in Second by lia.
  rewrite !add_unsigned,one_unsigned.
  rewrite (Z.mod_small (U p + U n)) by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma loop k left work s t :
  protected saved work = true ->
  locals s 4 = poolTop (heap s) -> U (lengthOf left s) <= U (free (heap s)) ->
  step P (exec P k) (Seq work (trimCall left)) s = Ok (Normal,t) -> Room t.
Proof.
  intros Clean Top Space Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[sig mid] [Work End]]. destruct sig; try discriminate End.
  destruct (transfer _ _ _ _ _ Clean Work) as [Loc [Still Free]].
  apply (trim k mid t (total left) (lengthOf left mid)); [|destruct left;reflexivity| |exact End].
  - rewrite (Loc 4%nat ltac:(unfold saved;cbn;auto)),Still. exact Top.
  - rewrite Free. unfold lengthOf.
    rewrite (Loc 6%nat ltac:(unfold saved;cbn;auto 6)),
      (Loc 1%nat ltac:(unfold saved;cbn;auto)),(Loc 5%nat ltac:(unfold saved;cbn;auto)).
    exact Space.
Qed.
Lemma writeLeft k a b c s t :
  protected saved (shiftLeft a b c) = true ->
  locals s 4 = poolTop (heap s) -> U (lengthOf true s) <= U (free (heap s)) ->
  step P (exec P k) (leftLoop a b c) s = Ok (Normal,t) -> Room t.
Proof.
  intros Clean Top Space Run. unfold leftLoop in Run.
  do 3 rewrite <- runtime_sequence_associate in Run.
  exact (loop k true _ s t Clean Top Space Run).
Qed.
Lemma writeRight k a s t :
  protected saved a = true ->
  locals s 4 = poolTop (heap s) -> U (lengthOf false s) <= U (free (heap s)) ->
  step P (exec P k) (rightLoop a) s = Ok (Normal,t) -> Room t.
Proof. exact (loop k false a s t). Qed.
Lemma leftSilent u v z :
  protected saved (shiftLeft u v z) = true ->
  AguaLPendingSliceSingle.clean (leftLoop u v z) = true.
Proof.
  intro Clean. unfold protected,shiftLeft in Clean. apply andb_true_iff in Clean as [Both _].
  apply andb_true_iff in Both as [Parts _].
  cbn [AguaLPendingSliceSingle.clean] in Parts.
  rewrite !andb_true_iff in Parts. destruct Parts as [[[A _] B] C].
  change (AguaLPendingSliceSingle.clean u && (true &&
    (AguaLPendingSliceSingle.clean v && (AguaLPendingSliceSingle.clean z && true))) = true).
  rewrite A,B,C. reflexivity.
Qed.
Lemma rightSilent u : protected saved u = true ->
  AguaLPendingSliceSingle.clean (rightLoop u) = true.
Proof.
  intro Clean. unfold protected in Clean. apply andb_true_iff in Clean as [Both _].
  apply andb_true_iff in Both as [A _].
  change (AguaLPendingSliceSingle.clean u && true = true). rewrite A. reflexivity.
Qed.
Local Opaque leftLoop rightLoop.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac get_amount m d H :=
  destruct (X64Words.eqb d (W 1)); reduce_body H;
  [lazymatch type of H with
   | context[ld64 m ?arr ?off] =>
      destruct (ld64 m arr off) as [w|err]; reduce_body H; [|discriminate H]
   end|].
Local Ltac zero_case m t H :=
  let Eq := fresh "Eq" in injection H as Eq; subst t;
  split;[reflexivity|change (U (W 0) <= U (free m));rewrite zero_unsigned;exact (proj1 (U_range _))].
Local Ltac begin_shift :=
  unfold init;split;[exact I|];intros t0 Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  split;[exact I|];intros t1 First;cbn [step evalE bind] in First;injection First as A;subst t1;
  split;[exact I|];intros t2 Second;cbn [step evalE bind] in Second;injection Second as B;subst t2.
Local Ltac left_case m H Clean :=
  let First := fresh "First" in let Second := fresh "Second" in let Fits := fresh "Fits" in
  lazymatch type of H with
  | context[U ?available <=? U ?n] =>
    destruct (U available <=? U n) eqn:First; reduce_body H; [discriminate H|];
    apply Z.leb_gt in First;
    lazymatch type of H with
    | context[U ?remaining <? U ?p] =>
      destruct (U remaining <? U p) eqn:Second;
      reduce_body H; [discriminate H|]; apply Z.ltb_ge in Second;
      pose proof (leftRoom m n p First Second) as Fits
    end
  end;
  lazymatch type of H with
  | step _ _ (leftLoop ?a ?b ?c) ?s = _ =>
    exact (writeLeft _ a b c s _ Clean eq_refl Fits H)
  end.
Lemma shl fd k a b c d m : lookup P "nat_shl" = Some fd ->
  Safe k (body fd) (State m (localsInit [a;b;c;d])).
Proof.
  intro Find. rewrite leftCodeAt in Find. injection Find as Decl. subst fd.
  destruct leftShape as (u & v & z & Layout & Clean).
  pose proof (leftSilent _ _ _ Clean) as Silent.
  rewrite Layout. unfold leftCode. begin_shift.
  apply after.
  { cbn [AguaLPendingSliceSingle.clean amount guard]. rewrite Silent. reflexivity. }
  intros t Run. apply AguaLPendingSliceGuards.publish.
  unfold amount,guard,room in Run. reduce_body Run.
  destruct (X64Words.eqb b (W 0)); reduce_body Run;[zero_case m t Run|].
  destruct (U (W 1) <? U d); reduce_body Run;[discriminate Run|].
  get_amount m d Run; left_case m Run Clean.
Qed.
Local Ltac right_case m t H Clean :=
  let Space := fresh "Space" in
  lazymatch type of H with
  | context[U ?p <? U ?n] => destruct (U p <? U n)
  end; reduce_body H; [|zero_case m t H];
  lazymatch type of H with
  | context[U ?available <? U ?n] =>
    destruct (U available <? U n) eqn:Space; reduce_body H; [discriminate H|];
    apply Z.ltb_ge in Space
  end;
  lazymatch type of H with
  | context[ld64 m ?arr ?off] =>
    destruct (ld64 m arr off) as [val|err]; reduce_body H; [|discriminate H]
  end;
  lazymatch type of H with
  | step _ _ (rightLoop ?a) ?s = _ =>
    exact (writeRight _ a s _ Clean eq_refl Space H)
  end.
Lemma shr fd k a b c d m : lookup P "nat_shr" = Some fd ->
  Safe k (body fd) (State m (localsInit [a;b;c;d])).
Proof.
  intro Find. rewrite rightCodeAt in Find. injection Find as Decl. subst fd.
  destruct rightShape as (u & Layout & Clean).
  pose proof (rightSilent _ Clean) as Silent.
  rewrite Layout. unfold rightCode. begin_shift.
  apply after.
  { cbn [AguaLPendingSliceSingle.clean amount guard]. rewrite Silent. reflexivity. }
  intros t Run. apply AguaLPendingSliceGuards.publish.
  unfold amount,guard,room in Run. reduce_body Run.
  destruct (U d <? U (W 2)); reduce_body Run.
  - get_amount m d Run;right_case m t Run Clean.
  - destruct (U (W 144115188075855872) <=? U b); reduce_body Run;[discriminate Run|].
    zero_case m t Run.
Qed.
End AguaLPendingSliceShift.
