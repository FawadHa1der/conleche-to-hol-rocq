(** Follow the successful prefix up to publication of each new list.
    The cursor guards and upper-capacity invariant justify the recursive
    copy. A one-word publication uses the actual str_ls1 argument. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingPoolLists AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaLPendingPersistentCode AguaLPendingWorkerPoolCursor
  AguaLPendingTempListPublish AguaLPendingTempListCopy AguaLPendingTempListFresh
  AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListProducers.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Local Notation special := AguaLPendingTempListPublish.producer.
Definition policy (p:program) :=
  forallb (fun e => negb (AguaLPendingPersistentCode.active (fst e)) ||
    special (fst e) || quiet (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall f fd, lookup p f = Some fd ->
  AguaLPendingPersistentCode.active f = true -> special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [policy forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    intro Yes. rewrite Yes in Head. exact Head.
  - exact (IH Tail owner fd Lookup).
Qed.


Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite test a b => forall v, evalC test s = Ok v ->
      if v then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => f = "intern_ls" ->
      forall o n, evalArgs es s = Ok [o;n] -> Payload (heap s) o n
  | _ => True
  end.
Lemma trivial k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. intros [|] _;[exact (IHa k s A)|exact (IHb k s B)].
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate.
Qed.

Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.

Local Ltac proceed t H := split;[apply trivial;reflexivity|];intros t H.
Local Ltac next t H :=
  let Eq := fresh "Eq" in reduce_body H; injection H as Eq; subst t.
Local Ltac begin_read m H t :=
  reduce_body H;
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; next t H.
Local Ltac deliver :=
  split;[|intros;apply trivial;reflexivity];
  intros _ o len Actual; reduce_body Actual; injection Actual as OffEq LenEq; subst o len.

Lemma many k m args :
  AguaLPendingWorkerPoolCursor.Hot m ->
  AguaLPendingTempListCopy.Span m (localsInit args 0) (localsInit args 1) ->
  Scope k (body AguaCheckerSourceFn1531) (State m (localsInit args)).
Proof.
  intros [Small Hot] Vector. cbn [body AguaCheckerSourceFn1531].
  proceed a StepA. begin_read m StepA a. proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  proceed d StepD. reduce_body StepD. expand StepD.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m))) eqn:First;
    reduce_body StepD;[discriminate|]. next d StepD.
  proceed e StepE. reduce_body StepE. expand StepE.
  destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <?
    U (nth 1 args (W 0))) eqn:Second; reduce_body StepE;[discriminate|]. next e StepE.
  apply Z.ltb_ge in First. apply Z.ltb_ge in Second.
  pose proof (fit m (poolTop m) (nth 1 args (W 0)) Small (proj1 Hot) First Second) as Bound.
  assert (Room : U (poolIndex (poolTop m)) + U (nth 1 args (W 0)) < 1099511627776).
  { change (capacity m < 1099511627776) in Small. lia. }
  proceed f StepF. reduce_body StepF. rewrite invoke_from_run in StepF. reduce_body StepF.
  destruct (run P k "spn_pool" [nth 0 args (W 0);poolTop m;nth 1 args (W 0)] m)
    as [[ws mid]|err] eqn:Write;reduce_body StepF;[|discriminate]. next f StepF.
  proceed g StepG. reduce_body StepG.
  destruct (bound (W 0) (words mid (tier0 1)));reduce_body StepG;[|discriminate]. next g StepG.
  deliver. change (Payload (set64 mid (tier0 1) (W 0) (add (poolTop m) (nth 1 args (W 0))))
    (poolTop m) (nth 1 args (W 0))). apply AguaLPendingTempListCopy.publish.
  exact (AguaLPendingTempListCopy.copy _ _ _ _ _ _ _ (proj1 Hot) Room Write Vector).
Qed.

Lemma one k m args :
  AguaLPendingWorkerPoolCursor.Hot m -> Low (localsInit args 0) ->
  Scope k (body AguaCheckerSourceFn1549) (State m (localsInit args)).
Proof.
  intros [_ Hot] Narrow. cbn [body AguaCheckerSourceFn1549].
  proceed a StepA. begin_read m StepA a. proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  proceed d StepD. reduce_body StepD. expand StepD.
  rewrite (offset (poolTop m) (proj1 Hot)) in StepD.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body StepD;[discriminate|]. next d StepD.
  proceed e StepE. reduce_body StepE. expand StepE. rewrite (offset (poolTop m) (proj1 Hot)) in StepE.
  destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
    reduce_body StepE; [|discriminate]. next e StepE.
  proceed f StepF. reduce_body StepF.
  match type of StepF with context [bound (W 0) ?xs] =>
    destruct (bound (W 0) xs) end; reduce_body StepF; [|discriminate]. next f StepF.
  deliver. exact (AguaLPendingTempListCopy.single m (poolTop m) (localsInit args 0)
    (add (poolTop m) (W 1)) Narrow Room).
Qed.
End AguaLPendingTempListProducers.
Print Assumptions AguaLPendingTempListProducers.many.
Print Assumptions AguaLPendingTempListProducers.one.
