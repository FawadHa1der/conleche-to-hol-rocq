(** A successful original VG decode fixes the precise input handles of
    all four kinds of promotion sites. In particular the source list
    remains readable throughout the interleaved promote_n calls and writes:
    the old live array is strictly below each fresh destination. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArrayWrites
  AguaLArenaHandle AguaLArenaMemory AguaLArenaSlots AguaLArenaPromotionList
  AguaLFrontIdGet AguaLDlpCopyWords AguaLErecAllocMeaning AguaLErecStoredFields
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteFrame AguaLEnvPromoteSlice
  AguaLEnvPromoteCv AguaLEnvPromoteVg AguaLEnvPromoteOuter
  AguaCheckerSourceProgram AguaCheckerSourcePart011.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArrayWrites
  AguaLArenaHandle AguaLArenaMemory AguaLArenaSlots AguaLArenaPromotionList
  AguaLFrontIdGet AguaLDlpCopyWords AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvPromoteCv AguaLEnvPromoteVg AguaLEnvPromoteOuter.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteInputs.

Lemma cv_read_code : lookup AguaCheckerSourceProgram "cv_rd" = Some AguaCheckerSourceFn0380.
Proof. reflexivity. Qed.

Lemma one_one : add (W 1) (W 1) = W 2. Proof. reflexivity. Qed.
Lemma one_two : add (W 1) (W 2) = W 3. Proof. reflexivity. Qed.
Lemma one_three : add (W 1) (W 3) = W 4. Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W add sub decode encode ld64 invoke run.

Definition field m g i := readWord m (tier0 136) (add g (W i)).

Lemma cv_read fuel g m raw t :
  run AguaCheckerSourceProgram fuel "cv_rd" [add g (W 1)] m = Ok (raw,t) ->
  raw = [field m g 1;field m g 2;field m g 3;field m g 4].
Proof.
  intro Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ cv_read_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|fuel]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0380 body step evalArgs evalE evalBin bind heap locals localsInit nth] in Body.
  repeat rewrite X64Words.add_assoc in Body.
  rewrite one_one,one_two,one_three in Body.
  destruct (ld64 m (tier0 136) (add g (W 1))) as [a|err] eqn:A;
    cbn [bind] in Body; [|discriminate].
  destruct (ld64 m (tier0 136) (add g (W 2))) as [b|err] eqn:B;
    cbn [bind] in Body; [|discriminate].
  destruct (ld64 m (tier0 136) (add g (W 3))) as [c|err] eqn:C;
    cbn [bind] in Body; [|discriminate].
  destruct (ld64 m (tier0 136) (add g (W 4))) as [d|err] eqn:D;
    cbn [bind] in Body; [|discriminate].
  injection Body as Signal StateEq. subst sig.
  unfold field. rewrite (front_id_ld64 _ _ _ _ A), (front_id_ld64 _ _ _ _ B),
    (front_id_ld64 _ _ _ _ C), (front_id_ld64 _ _ _ _ D). exact Values.
Qed.

Lemma live m g i w :
  nth_error (active m) (Z.to_nat (U g) + i) = Some w ->
  field m g (Z.of_nat i) = w.
Proof.
  unfold active. rewrite nth_error_firstn.
  destruct ((Z.to_nat (U g) + i) <? Z.to_nat (U (readWord m (tier0 1) (W 129))))%nat
    eqn:Inside; [|discriminate]. apply Nat.ltb_lt in Inside. intro Entry.
  pose proof (U_range g). pose proof (U_range (readWord m (tier0 1) (W 129))).
  assert (Addr : U (add g (W (Z.of_nat i))) = U g + Z.of_nat i).
  { apply (AguaLErecStoredFields.address g (Z.of_nat i + 1)); lia. }
  unfold field. rewrite read_word_nat, Addr. unfold readAt.
  replace (Z.to_nat (U g + Z.of_nat i)) with (Z.to_nat (U g) + i)%nat by lia.
  rewrite Entry. reflexivity.
Qed.

Lemma live_handle k m g i h :
  handleAt k (active m) (Z.to_nat (U g) + i) = Some h ->
  field m g (Z.of_nat i) = encode h.
Proof.
  intro H. apply handleAt_spec in H as (w & Entry & Fit & Eq).
  rewrite (live _ _ _ _ Entry), <- Eq. symmetry. apply encode_decode. exact Fit.
Qed.

Lemma live_nat m g i n :
  natAt (active m) (Z.to_nat (U g) + i) = Some n ->
  Z.to_nat (U (field m g (Z.of_nat i))) = n.
Proof.
  unfold natAt. destruct (nth_error (active m) (Z.to_nat (U g) + i))
    as [w|] eqn:Entry; [|discriminate].
  intro H. rewrite (live _ _ _ _ Entry). injection H as Eq. exact Eq.
Qed.

Lemma decoded_fields fuel g m raw t old :
  decVG (active m) (Z.to_nat (U g)) = Some old ->
  run AguaCheckerSourceProgram fuel "cv_rd" [add g (W 1)] m = Ok (raw,t) ->
  nameField raw = encode (cvName (cv old)) /\ typeField raw = encode (cvType (cv old)) /\
  hslice NameKind (active m) (Z.to_nat (U (offsetField raw)))
    (Z.to_nat (U (countField raw))) = Some (cvLevels (cv old)).
Proof.
  intros Decode Read. rewrite (cv_read _ _ _ _ _ Read).
  unfold decVG in Decode. destruct (natAt (active m) (Z.to_nat (U g))) as [k|]; [|discriminate].
  destruct (decVK k) as [vk|]; [|discriminate].
  destruct (decCV (active m) (Z.to_nat (U g) + 1)%nat) as [hdr|] eqn:Header; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 5)%nat) as [v|]; [|discriminate].
  injection Decode as Old. subst old.
  unfold decCV in Header.
  replace (Z.to_nat (U g) + 1 + 1)%nat with (Z.to_nat (U g) + 2)%nat in Header by lia.
  replace (Z.to_nat (U g) + 1 + 3)%nat with (Z.to_nat (U g) + 4)%nat in Header by lia.
  destruct (handleAt NameKind (active m) (Z.to_nat (U g) + 1)%nat) as [n|] eqn:Name; [|discriminate].
  destruct (hlist NameKind (active m) (Z.to_nat (U g) + 2)%nat) as [ns|] eqn:Params; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 4)%nat) as [ty|] eqn:Ty; [|discriminate].
  injection Header as Hdr. subst hdr.
  split; [exact (live_handle _ _ _ _ _ Name)|]. split; [exact (live_handle _ _ _ _ _ Ty)|].
  unfold hlist in Params.
  replace (Z.to_nat (U g) + 2 + 1)%nat with (Z.to_nat (U g) + 3)%nat in Params by lia.
  destruct (natAt (active m) (Z.to_nat (U g) + 2)%nat) as [o|] eqn:Offset; [|discriminate].
  destruct (natAt (active m) (Z.to_nat (U g) + 3)%nat) as [l|] eqn:Length; [|discriminate].
  rewrite <- (live_nat _ _ _ _ Offset), <- (live_nat _ _ _ _ Length) in Params. exact Params.
Qed.

Definition Below src m q :=
  forall i w, nth_error src i = Some w ->
    (i < Z.to_nat (U q))%nat /\ nth_error (words m (tier0 136)) i = Some w.

Lemma allocated m len q middle :
  Outcome m len q middle -> Below (active m) middle q /\ U q + U len < wordModulus.
Proof.
  intros (Base & _ & _ & Next & Pool & _). split.
  - intros i w Entry. unfold active in Entry. rewrite <- Base, nth_error_firstn in Entry.
    destruct (i <? Z.to_nat (U q))%nat eqn:InRange; [|discriminate].
    split; [apply Nat.ltb_lt; exact InRange|rewrite Pool; exact Entry].
  - rewrite <- Next. exact (proj2 (U_range _)).
Qed.

Lemma advance src m q w :
  U (add q (W 1)) = U q + 1 ->
  Below src m q -> Below src (set64 m (tier0 136) q w) (add q (W 1)).
Proof.
  intros Next Before i x Entry. destruct (Before _ _ Entry) as [Small Found].
  split; [rewrite Next; pose proof (U_range q); lia|].
  change (nth_error (setZ (words m (tier0 136)) (U q) w) i = Some x).
  rewrite setZ_nonnegative by exact (proj1 (U_range _)). rewrite nth_setAt.
  rewrite (proj2 (Nat.eqb_neq i (Z.to_nat (U q))) ltac:(lia)). exact Found.
Qed.

(** The state threaded to the next call includes the actual freshly
    stored word. The interpreter budget decreases once per element. *)
Inductive Traced : nat -> mem -> word -> word -> word -> mem ->
                   list (handle NameKind) -> list word -> Prop :=
| finish k m o len q : X64Words.eqb len (W 0) = true ->
    Traced (Datatypes.S k) m o len q m [] []
| next k m o len q h hs w after final ws :
    X64Words.eqb len (W 0) = false ->
    ld64 m (tier0 136) o = Ok (encode h) ->
    run AguaCheckerSourceProgram k "promote_n" [cwf;encode h] m = Ok ([w],after) ->
    bound q (words after (tier0 136)) = true ->
    Traced k (set64 after (tier0 136) q w) (add o (W 1)) (sub len (W 1))
      (add q (W 1)) final hs ws ->
    Traced (Datatypes.S k) m o len q final (h::hs) (w::ws).

Local Opaque set64.

Theorem traced fuel m o len q final ws :
  AguaLEnvPromoteSlice.Writes Names cwf fuel m o len q final ws ->
  forall src off start hs,
    readHandles NameKind src off (seq start (Z.to_nat (U len))) = Some hs ->
    Below src m q ->
    (off + start = Z.to_nat (U o))%nat ->
    U q + U len < wordModulus ->
    Traced fuel m o len q final hs ws.
Proof.
  intro Walk. induction Walk as
    [k m o len q Empty|k m o len q x vs after final ws Nonzero Read Call Room Tail IH];
    intros src off start hs ListRead Before At Space.
  - apply X64Words.eqb_spec in Empty. rewrite Empty,zero_unsigned in ListRead.
    cbn [Z.to_nat seq readHandles] in ListRead. injection ListRead as Nil. subst hs.
    apply finish. rewrite Empty. apply X64Words.eqb_refl.
  - pose proof (decrement len Nonzero) as Count. rewrite Count in ListRead.
    cbn [seq readHandles] in ListRead.
    destruct (handleAt NameKind src (off + start)) as [h|] eqn:Head; [|discriminate].
    destruct (readHandles NameKind src off (seq (Datatypes.S start) (Z.to_nat (U (sub len (W 1))))))
      as [rest|] eqn:Rest; [|discriminate].
    injection ListRead as Cons. subst hs.
    apply handleAt_spec in Head as (v & Entry & Fit & Decode).
    destruct (Before _ _ Entry) as [Earlier Found].
    assert (Input : x = encode h).
    { rewrite <- Decode, encode_decode by exact Fit.
      rewrite <- (front_id_ld64 _ _ _ _ Read), read_word_nat. unfold readAt.
      rewrite <- At, Found. reflexivity. }
    subst x.
    destruct (AguaLEnvPromoteOuter.execution NRoot k cwf (encode h) m vs after Call)
      as (j & w & _ & Values & _). subst vs.
    apply (next k m o len q h rest w after final ws Nonzero Read Call Room).
    pose proof (U_range q). pose proof (U_range o). pose proof (U_range len).
    pose proof (U_range (sub len (W 1))).
    assert (Positive : 0 < U len).
    { unfold X64Words.eqb in Nonzero. rewrite zero_unsigned in Nonzero.
      apply Z.eqb_neq in Nonzero. lia. }
    assert (Next : U (add q (W 1)) = U q + 1).
    { rewrite add_unsigned, one_unsigned. apply Z.mod_small. lia. }
    apply (IH src off (Datatypes.S start) rest Rest).
    + apply advance; [exact Next|].
      destruct (AguaLEnvPromoteSlice.element Names _ _ _ _ _ Call) as [Pool _].
      intros i y E. rewrite Pool. apply Before. exact E.
    + rewrite add_unsigned, one_unsigned, Z.mod_small by lia. lia.
    + rewrite Next, sub_unsigned, one_unsigned, Z.mod_small by lia. lia.
Qed.

End AguaLEnvPromoteInputs.
Print Assumptions AguaLEnvPromoteInputs.decoded_fields.
Print Assumptions AguaLEnvPromoteInputs.traced.
