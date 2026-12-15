(** The six calls of promote_vg in ConAgua/Arena/PromoteRec.lean.
    Read the original tag and value, follow promotion of the header and
    expression, and read the new six-word record back at the returned pointer.
    The final decoding requires the promoted handles to fit in 32 bits. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaPromotionList AguaLFrontIdGet
  AguaLDlpCopyWords AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLErecPreserved AguaLErecWritePrefix AguaLErecStoredFields AguaLErecParameterWords
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteFrame AguaLEnvPromoteSlice
  AguaLEnvPromoteCv AguaCheckerErecAlloc AguaCheckerSourceProgram
  AguaCheckerSourcePart042 AguaCheckerSourcePart052.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaPromotionList AguaLFrontIdGet
  AguaLDlpCopyWords AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLErecStoredFields AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteVg.

Lemma read_code : lookup AguaCheckerSourceProgram "vg_rd" = Some AguaCheckerSourceFn1670.
Proof. reflexivity. Qed.
Lemma write_code : lookup AguaCheckerSourceProgram "vg_wr" = Some AguaCheckerSourceFn1671.
Proof. reflexivity. Qed.
Lemma promote_code : lookup AguaCheckerSourceProgram "promote_vg" = Some AguaCheckerSourceFn1357.
Proof. reflexivity. Qed.

Definition store m d k nm q l ty x :=
  set64 (set64 (set64 (set64 (set64 (set64 m (tier0 136) d k)
    (tier0 136) (add d (W 1)) nm) (tier0 136) (add d (W 2)) q)
    (tier0 136) (add d (W 3)) l) (tier0 136) (add d (W 4)) ty)
    (tier0 136) (add d (W 5)) x.

Lemma store_words m d k nm q l ty x :
  store m d k nm q l ty x = writeWords m d [k;nm;q;l;ty;x].
Proof.
  unfold store. cbn [writeWords]. repeat rewrite X64Words.add_assoc. reflexivity.
Qed.

Definition tagAt m g := readWord m (tier0 136) g.
Definition valueAt m g := readWord m (tier0 136) (add g (W 5)).
Definition fields tag c x :=
  [tag;nameField c;offsetField c;countField c;typeField c;hd (W 0) x].
Definition promotedGroup vk levels c x :=
  VG vk (CV (decode (nameField c)) levels (decode (typeField c))) (decode (hd (W 0) x)).

Local Opaque AguaCheckerSourceProgram U W add decode set64 ld64 bound invoke run.

Lemma read fuel g m values final :
  run AguaCheckerSourceProgram fuel "vg_rd" [g] m = Ok (values,final) ->
  values = [tagAt m g;valueAt m g] /\ final = m /\
  ld64 m (tier0 136) g = Ok (tagAt m g) /\
  ld64 m (tier0 136) (add g (W 5)) = Ok (valueAt m g).
Proof.
  intro Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ read_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|fuel]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1670 body step evalArgs evalE evalBin bind locals localsInit nth heap] in Body.
  destruct (ld64 m (tier0 136) g) as [tag|err] eqn:Tag; cbn [bind] in Body; [|discriminate].
  destruct (ld64 m (tier0 136) (add g (W 5))) as [x|err] eqn:Value;
    cbn [bind] in Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u values.
  unfold tagAt, valueAt. rewrite (front_id_ld64 _ _ _ _ Tag), (front_id_ld64 _ _ _ _ Value).
  split; [reflexivity|]. split; [exact (f_equal heap Last)|]. split; reflexivity.
Qed.

Lemma write fuel d k nm q l ty x m values final :
  run AguaCheckerSourceProgram fuel "vg_wr" [d;k;nm;q;l;ty;x] m = Ok (values,final) ->
  values = [W 0] /\ final = writeWords m d [k;nm;q;l;ty;x].
Proof.
  intro Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ write_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|fuel]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1671 body step evalArgs evalE evalBin bind locals localsInit nth heap] in Body.
  repeat match type of Body with
  | context [if bound ?address ?array then _ else _] =>
      destruct (bound address array);
        cbn [bind step evalE evalArgs evalBin setHeap heap locals localsInit nth] in Body;
        [|discriminate]
  end.
  injection Body as Signal StateEq. subst sig u values.
  split; [reflexivity|]. rewrite <- store_words. exact (f_equal heap Last).
Qed.

(** The same interpreter budget is used for all six calls. The successful
    vg_rd returns its incoming heap, so promote_cv starts on cleared. *)
Definition Calls k g m cleared c header x expr bases reserved writes final :=
  (exists z, run AguaCheckerSourceProgram k "promote_clear" [] m = Ok (z,cleared)) /\
  run AguaCheckerSourceProgram k "vg_rd" [g] cleared =
    Ok ([tagAt m g;valueAt m g],cleared) /\
  run AguaCheckerSourceProgram k "promote_cv" [cwf;add g (W 1)] cleared = Ok (c,header) /\
  run AguaCheckerSourceProgram k "promote_e" [cwf;valueAt m g] header = Ok (x,expr) /\
  run AguaCheckerSourceProgram k "erec_alloc" [W 6] expr = Ok (bases,reserved) /\
  run AguaCheckerSourceProgram k "vg_wr" (hd (W 0) bases :: fields (tagAt m g) c x)
    reserved = Ok (writes,final).

Lemma execution fuel g vis s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_vg" [g;vis] s = Ok (values,t) ->
  locals t = locals s /\
  exists k cleared c header x expr bases reserved writes,
    fuel = Datatypes.S k /\ values = [hd (W 0) bases] /\
    Calls k g (heap s) cleared c header x expr bases reserved writes (heap t).
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ promote_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1357 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_clear" [] (heap s)) as [[z cleared]|err] eqn:Clear;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "vg_rd" [g] cleared) as [[r after]|err] eqn:Read;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  destruct (read _ _ _ _ _ Read) as (R & Same & _). subst r after.
  destruct (AguaLEnvPromoteFrame.frame "promote_clear" _ _ _ _ _ eq_refl
    (from_run _ _ _ _ _ _ Clear)) as [Pool _]. cbn [heap] in Pool.
  assert (Tag : tagAt cleared g = tagAt (heap s) g).
  { unfold tagAt, readWord. rewrite Pool. reflexivity. }
  assert (Val : valueAt cleared g = valueAt (heap s) g).
  { unfold valueAt, readWord. rewrite Pool. reflexivity. }
  rewrite Tag, Val in Read, Body.
  change (W 4000000000) with cwf in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [cwf;add g (W 1)] cleared)
    as [[c header]|err] eqn:Cv;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb hd tl] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_e" [cwf;valueAt (heap s) g] header)
    as [[x expr]|err] eqn:Expr;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [W 6] expr)
    as [[bases reserved]|err] eqn:Alloc;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "vg_wr"
    [hd (W 0) bases;tagAt (heap s) g;hd (W 0) c;hd (W 0) (tl c);
     hd (W 0) (tl (tl c));hd (W 0) (tl (tl (tl c)));hd (W 0) x] reserved)
    as [[writes final]|err] eqn:Write;
    cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  split; [reflexivity|]. exists k,cleared,c,header,x,expr,bases,reserved,writes.
  split; [reflexivity|]. split; [reflexivity|]. split; [exists z; exact Clear|].
  exact (conj Read (conj Cv (conj Expr (conj Alloc Write)))).
Qed.

Local Opaque exec.

(** The allocator supplies the write interval. The six stores do not
    change the top, the length, or any earlier record. *)
Lemma fresh m d reserved ws final :
  Outcome m (W 6) d reserved ->
  List.length ws = 6%nat ->
  final = writeWords reserved d ws ->
  ArrExt (active m) (active final) /\
  U (readWord final (tier0 1) (W 129)) = U d + 6 /\
  U d + 6 <= Z.of_nat (List.length (words final (tier0 136))) /\
  recordWords final d 6 = ws.
Proof.
  intros (Base & _ & Room & Top & Pool & _) Length Final. subst final.
  change (U (W 6)) with 6 in Room, Top.
  pose proof (U_range (readWord reserved (tier0 1) (W 129))).
  assert (Small : U d + Z.of_nat (List.length ws) < wordModulus).
  { rewrite Length. cbn [Z.of_nat]. lia. }
  assert (After : U d + 6 <= Z.of_nat (List.length (words (writeWords reserved d ws) (tier0 136)))).
  { rewrite AguaLEnvPromoteSlice.write_size, Pool. exact Room. }
  assert (New : U (readWord (writeWords reserved d ws) (tier0 1) (W 129)) = U d + 6).
  { rewrite AguaLErecWritePrefix.other_array by discriminate. exact Top. }
  split.
  - apply (extend m (writeWords reserved d ws) d Base ltac:(lia) ltac:(lia) ltac:(lia)).
    intros query Earlier. rewrite AguaLErecWritePrefix.earlier by assumption.
    unfold readWord. rewrite Pool. reflexivity.
  - split; [exact New|]. split; [exact After|].
    rewrite <- Length. apply AguaLErecParameterWords.written_slice; [exact Small|].
    rewrite Length, Pool. exact Room.
Qed.

Lemma decode_fields m d tag c x vk levels :
  U (readWord m (tier0 1) (W 129)) = U d + 6 ->
  U d + 6 <= Z.of_nat (List.length (words m (tier0 136))) ->
  recordWords m d 6 = fields tag c x ->
  decVK (Z.to_nat (U tag)) = Some vk ->
  Header (active m) c levels ->
  U (hd (W 0) x) < hmodulus ->
  decVG (active m) (Z.to_nat (U d)) = Some (promotedGroup vk levels c x).
Proof.
  intros Top Room Stored Kind [NameFit [TypeFit Slice]] Fit.
  unfold recordWords, fields, nameField, offsetField, countField, typeField in Stored.
  cbn [seq map Z.of_nat] in Stored. injection Stored as K N Q L T X.
  assert (At : forall i, (i < 6)%nat ->
    nth_error (active m) (Z.to_nat (U d) + i)%nat =
    Some (readWord m (tier0 136) (add d (W (Z.of_nat i))))).
  { intros i I. apply field; lia. }
  assert (Tag : natAt (active m) (Z.to_nat (U d)) = Some (Z.to_nat (U tag))).
  { unfold natAt. rewrite <- (Nat.add_0_r (Z.to_nat (U d))).
    rewrite At by lia. cbn [Z.of_nat]. rewrite K. reflexivity. }
  unfold decVG. rewrite Tag, Kind.
  pose proof (eq_trans (At 1%nat ltac:(lia)) (f_equal (@Some word) N)) as Read1.
  pose proof (eq_trans (At 2%nat ltac:(lia)) (f_equal (@Some word) Q)) as Read2.
  pose proof (eq_trans (At 3%nat ltac:(lia)) (f_equal (@Some word) L)) as Read3.
  pose proof (eq_trans (At 4%nat ltac:(lia)) (f_equal (@Some word) T)) as Read4.
  pose proof (eq_trans (At 5%nat ltac:(lia)) (f_equal (@Some word) X)) as Read5.
  unfold decCV, hlist, natAt, handleAt.
  repeat rewrite <- Nat.add_assoc. cbn [Nat.add].
  rewrite Read1, Read2, Read3, Read4, Read5. cbn [option_map].
  rewrite (proj2 (Z.ltb_lt _ _) NameFit), Slice,
    (proj2 (Z.ltb_lt _ _) TypeFit), (proj2 (Z.ltb_lt _ _) Fit). reflexivity.
Qed.

(** A successful source decode supplies the original kind and expression
    even if the backing array contains inactive space above the live top. *)
Lemma original m g old :
  decVG (active m) (Z.to_nat (U g)) = Some old ->
  decVK (Z.to_nat (U (tagAt m g))) = Some (vgKind old) /\
  valueAt m g = encode (jv old).
Proof.
  unfold decVG. destruct (natAt (active m) (Z.to_nat (U g))) as [k|] eqn:Kind;
    [|discriminate].
  destruct (decVK k) as [vk|] eqn:VK; [|discriminate].
  destruct (decCV (active m) (Z.to_nat (U g) + 1)%nat) as [cv0|]; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 5)%nat) as [v|] eqn:Val;
    [|discriminate].
  intro Result. injection Result as Eq. subst old. cbn [vgKind jv].
  split.
  - unfold natAt, active in Kind. rewrite nth_error_firstn in Kind.
    destruct (Z.to_nat (U g) <? Z.to_nat (U (readWord m (tier0 1) (W 129))))%nat;
      [|discriminate].
    unfold tagAt. rewrite read_word_nat. unfold readAt.
    destruct (nth_error (words m (tier0 136)) (Z.to_nat (U g))) as [w|]; [|discriminate].
    injection Kind as K. rewrite K. exact VK.
  - apply handleAt_spec in Val as (w & Index & Fit & Value). rewrite <- Value, encode_decode by exact Fit.
    unfold active in Index. rewrite nth_error_firstn in Index.
    destruct ((Z.to_nat (U g) + 5) <? Z.to_nat (U (readWord m (tier0 1) (W 129))))%nat
      eqn:Inside; [|discriminate]. apply Nat.ltb_lt in Inside.
    pose proof (U_range g). pose proof (U_range (readWord m (tier0 1) (W 129))).
    assert (Addr : U (add g (W 5)) = U g + 5).
    { apply (AguaLErecStoredFields.address g 6); lia. }
    unfold valueAt. rewrite read_word_nat. unfold readAt.
    replace (Z.to_nat (U (add g (W 5)))) with (Z.to_nat (U g) + 5)%nat by lia.
    rewrite Index. reflexivity.
Qed.

(** Every successful call with the ABI capacity bound has a fresh six-word
    result at the previous allocator top. The old prefix is unchanged even
    when some promoted words do not satisfy handle bounds. *)
Definition Result fuel g m values final :=
  exists k cleared c header x expr d reserved,
    fuel = Datatypes.S k /\ values = [d] /\
    Calls k g m cleared c header x expr [d] reserved [W 0] final /\
    AguaLEnvPromoteCv.Promoted k cwf (add g (W 1)) cleared c header /\
    Outcome expr (W 6) d reserved /\
    U (readWord final (tier0 1) (W 129)) = U d + 6 /\
    recordWords final d 6 = fields (tagAt m g) c x /\
    forall vk levels,
      decVK (Z.to_nat (U (tagAt m g))) = Some vk ->
      Header (active header) c levels ->
      U (hd (W 0) x) < hmodulus ->
      decVG (active final) (Z.to_nat (U d)) = Some (promotedGroup vk levels c x).

Theorem invocation fuel g vis s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_vg" [g;vis] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) /\ Result fuel g (heap s) values (heap t).
Proof.
  intros Small Call.
  destruct (execution _ _ _ _ _ _ Call)
    as (_ & k & cleared & c & header & x & expr & bases & reserved & writes & Fuel & Values & Trace).
  pose proof Trace as Steps.
  destruct Steps as ([z Clear] & Read & Cv & Expr & Alloc & Write).
  pose proof (from_run _ _ _ _ _ _ Clear) as ClearCall.
  pose proof (from_run _ _ _ _ _ _ Cv) as CvCall.
  pose proof (from_run _ _ _ _ _ _ Expr) as ExprCall.
  pose proof (from_run _ _ _ _ _ _ Alloc) as AllocCall.
  pose proof (call_pool _ _ _ _ _ _ _ ClearCall Small) as Small0.
  pose proof (call_pool _ _ _ _ _ _ _ CvCall Small0) as Small1.
  pose proof (call_pool _ _ _ _ _ _ _ ExprCall Small1) as Small2.
  pose proof (AguaLEnvPromoteFrame.keep "promote_clear" _ _ _ _ _ eq_refl ClearCall) as Before.
  destruct (AguaLEnvPromoteCv.typed _ _ _ _ _ _ Small0 CvCall) as [Prefix Promoted].
  pose proof (AguaLEnvPromoteFrame.keep "promote_e" _ _ _ _ _ eq_refl ExprCall) as After.
  destruct (checker_erec_alloc_meaning _ _ _ _ _ Small2 AllocCall)
    as (_ & d & Returned & Space).
  subst bases. cbn [heap] in Before, Prefix, Promoted, After, Space.
  destruct (write k d (tagAt (heap s) g) (nameField c) (offsetField c) (countField c)
    (typeField c) (hd (W 0) x) reserved writes (heap t) Write) as [Zero Heap].
  subst writes.
  destruct (fresh expr d reserved (fields (tagAt (heap s) g) c x) (heap t) Space eq_refl Heap)
    as (Grow & Top & Room & Stored).
  rewrite After in Grow. rewrite Before in Prefix.
  split.
  - intros i w Entry. apply Grow, Prefix. exact Entry.
  - exists k,cleared,c,header,x,expr,d,reserved.
    split; [exact Fuel|]. split; [exact Values|]. split; [exact Trace|].
    split; [exact Promoted|]. split; [exact Space|]. split; [exact Top|]. split; [exact Stored|].
    intros vk levels Kind [NameFit [TypeFit Slice]] Fit.
    apply (decode_fields _ _ _ _ _ _ _ Top Room Stored Kind); [|exact Fit].
    split; [exact NameFit|]. split; [exact TypeFit|].
    exact (hslice_ext _ _ _ _ _ _ Grow Slice).
Qed.

(** A decoded input discharges the kind check. The two remaining conditions
    concern precisely the returned header and promoted expression. *)
Theorem decoded fuel g vis s values t old :
  PoolSmall (heap s) ->
  decVG (active (heap s)) (Z.to_nat (U g)) = Some old ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_vg" [g;vis] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) /\
  exists k cleared c header x expr,
    fuel = Datatypes.S k /\
    AguaLEnvPromoteCv.Promoted k cwf (add g (W 1)) cleared c header /\
    run AguaCheckerSourceProgram k "promote_e" [cwf;encode (jv old)] header = Ok (x,expr) /\
    forall levels, Header (active header) c levels ->
      U (hd (W 0) x) < hmodulus ->
      decVG (active (heap t)) (Z.to_nat (U (hd (W 0) values))) =
        Some (promotedGroup (vgKind old) levels c x).
Proof.
  intros Small Input Call.
  destruct (original _ _ _ Input) as [Kind Val].
  destruct (invocation _ _ _ _ _ _ Small Call) as [Grow
    (k & cleared & c & header & x & expr & d & reserved & Fuel & Values & Trace &
     Promoted & _ & _ & _ & Decode)].
  destruct Trace as (_ & _ & _ & Expr & _).
  split; [exact Grow|]. exists k,cleared,c,header,x,expr.
  split; [exact Fuel|]. split; [exact Promoted|]. split; [rewrite <- Val; exact Expr|].
  rewrite Values. intro levels. exact (Decode _ levels Kind).
Qed.

(** The only remaining size obligations refer to actual promotion results.
    In particular the level vector is the exact list produced by the walk. *)
Definition Fits c x ws :=
  U (nameField c) < hmodulus /\ U (typeField c) < hmodulus /\
  Forall (fun w => U w < hmodulus) ws /\ U (hd (W 0) x) < hmodulus.

Definition ReturnedWords fuel g m old c x ws :=
  exists k cleared header expr d reserved final j raw m0 names m1 q m2 types walkFuel middle,
    fuel = Datatypes.S k /\
    Calls k g m cleared c header x expr [d] reserved [W 0] final /\
    valueAt m g = encode (jv old) /\
    k = Datatypes.S j /\
    AguaLEnvPromoteCv.Calls j cwf (add g (W 1)) cleared raw m0 names m1 [q] m2 types header /\
    c = [hd (W 0) names;q;countField raw;hd (W 0) types] /\
    j = Datatypes.S walkFuel /\
    Outcome m1 (countField raw) q middle /\
    AguaLEnvPromoteSlice.Writes Names cwf walkFuel middle (offsetField raw)
      (countField raw) q m2 ws /\
    List.length ws = Z.to_nat (U (countField raw)).

Theorem decoded_words fuel g vis s values t old :
  PoolSmall (heap s) ->
  decVG (active (heap s)) (Z.to_nat (U g)) = Some old ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_vg" [g;vis] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) /\
  exists c x ws, ReturnedWords fuel g (heap s) old c x ws /\
    (Fits c x ws ->
      decVG (active (heap t)) (Z.to_nat (U (hd (W 0) values))) =
        Some (promotedGroup (vgKind old) (map (@decode NameKind) ws) c x)).
Proof.
  intros Small Input Call.
  destruct (original _ _ _ Input) as [Kind Val].
  destruct (invocation _ _ _ _ _ _ Small Call) as [Grow
    (k & cleared & c & header & x & expr & d & reserved & Fuel & Values & Trace &
     Promoted & _ & _ & _ & Decode)].
  destruct Promoted as (j & raw & m0 & names & m1 & q & m2 & types & walkFuel & middle & ws &
    Budget & Cv & Fields & WalkBudget & Alloc & Walk & Length & HeaderFit).
  split; [exact Grow|]. exists c,x,ws. split.
  - exists k,cleared,header,expr,d,reserved,(heap t),j,raw,m0,names,m1,q,m2,types,walkFuel,middle.
    exact (conj Fuel (conj Trace (conj Val (conj Budget (conj Cv (conj Fields
      (conj WalkBudget (conj Alloc (conj Walk Length))))))))).
  - intros (Name & Ty & Levels & Value). rewrite Values.
    apply (Decode _ _ Kind); [|exact Value]. apply HeaderFit; [| |exact Levels].
    + rewrite Fields in Name. exact Name.
    + rewrite Fields in Ty. exact Ty.
Qed.

End AguaLEnvPromoteVg.
