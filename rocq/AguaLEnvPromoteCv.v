(** The four actual promote_cv subcalls. The returned name and type stem
    from promote_n and promote_e, and the copied parameter vector consists
    exactly of the results of the promote_n_list iterations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle
  AguaLArenaPromotionList AguaLArenaPromotionSlice AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLEnvRec AguaLEnvRecReadback AguaLEnvRecCi
  AguaLEnvPromoteFrame AguaLEnvPromoteSlice AguaCheckerSourceProgram
  AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle
  AguaLArenaPromotionList AguaLArenaPromotionSlice AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLEnvRec AguaLEnvRecReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteCv.

Definition cwf := W 4000000000.
Definition Header a c levels :=
  U (hd (W 0) c) < hmodulus /\
  U (hd (W 0) (tl (tl (tl c)))) < hmodulus /\
  hslice NameKind a (Z.to_nat (U (hd (W 0) (tl c))))
    (Z.to_nat (U (hd (W 0) (tl (tl c))))) = Some levels.

Lemma cv_code :
  lookup AguaCheckerSourceProgram "promote_cv" = Some AguaCheckerSourceFn1339.
Proof. reflexivity. Qed.
Lemma names_zero : sliceKind (W 0) = Names.
Proof. reflexivity. Qed.

Definition nameField c := hd (W 0) c.
Definition offsetField c := hd (W 0) (tl c).
Definition countField c := hd (W 0) (tl (tl c)).
Definition typeField c := hd (W 0) (tl (tl (tl c))).

Definition Calls k f pointer m fields m0 names m1 bases m2 types final :=
  run AguaCheckerSourceProgram k "cv_rd" [pointer] m = Ok (fields,m0) /\
  run AguaCheckerSourceProgram k "promote_n" [f;nameField fields] m0 = Ok (names,m1) /\
  run AguaCheckerSourceProgram k "promote_slice"
    [W 0;f;offsetField fields;countField fields] m1 = Ok (bases,m2) /\
  run AguaCheckerSourceProgram k "promote_e" [f;typeField fields] m2 = Ok (types,final).

Local Opaque AguaCheckerSourceProgram U W invoke run.

Lemma execution fuel f pointer s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_cv" [f;pointer] s = Ok (values,t) ->
  exists k fields m0 names m1 bases m2 types,
    fuel = Datatypes.S k /\
    Calls k f pointer (heap s) fields m0 names m1 bases m2 types (heap t) /\
    values = [hd (W 0) names;hd (W 0) bases;countField fields;hd (W 0) types].
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ cv_code Call) as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1339 body step evalArgs evalE bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "cv_rd" [pointer] (heap s)) as [[fields m0]|err] eqn:Read;
    cbn [step evalArgs evalE bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_n" [f;hd (W 0) fields] m0)
    as [[names m1]|err] eqn:Name;
    cbn [step evalArgs evalE bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_slice"
    [W 0;f;hd (W 0) (tl fields);hd (W 0) (tl (tl fields))] m1)
    as [[bases m2]|err] eqn:Slice;
    cbn [step evalArgs evalE bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_e" [f;hd (W 0) (tl (tl (tl fields)))] m2)
    as [[types m3]|err] eqn:TypeCall;
    cbn [step evalArgs evalE bind setLocs setLoc locals localsInit nth Nat.eqb] in Body;
    [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  exists k,fields,m0,names,m1,bases,m2,types. split; [reflexivity|].
  split; [exact (conj Read (conj Name (conj Slice TypeCall)))|reflexivity].
Qed.

Local Opaque exec.
Lemma from_run k name args m values after :
  run AguaCheckerSourceProgram k name args m = Ok (values,after) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args (State m (localsInit [])) = Ok (values,State after (localsInit [])).
Proof. intro Run. rewrite invoke_from_run. cbn [heap locals]. rewrite Run. reflexivity. Qed.

(** Separating these bounds is essential. For instance a successful memo
    hit alone gives a word, while decCV requires a 32-bit handle. *)
Definition Promoted fuel f pointer m values final :=
  exists k fields m0 names m1 q m2 types fuelList middle ws,
    fuel = Datatypes.S k /\
    Calls k f pointer m fields m0 names m1 [q] m2 types final /\
    values = [hd (W 0) names;q;countField fields;hd (W 0) types] /\
    k = Datatypes.S fuelList /\
    Outcome m1 (countField fields) q middle /\
    AguaLEnvPromoteSlice.Writes Names f fuelList middle (offsetField fields)
      (countField fields) q m2 ws /\
    List.length ws = Z.to_nat (U (countField fields)) /\
    (U (hd (W 0) names) < hmodulus ->
     U (hd (W 0) types) < hmodulus ->
     Forall (fun w => U w < hmodulus) ws ->
     Header (active final) values (map (@decode NameKind) ws)).

Theorem typed fuel f pointer s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_cv" [f;pointer] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) /\
  Promoted fuel f pointer (heap s) values (heap t).
Proof.
  intros Small Call.
  destruct (execution _ _ _ _ _ _ Call)
    as (k & fields & m0 & names & m1 & bases & m2 & types & Fuel & Trace & Result).
  destruct Trace as (Read & Name & Slice & TypeCall).
  pose proof (from_run _ _ _ _ _ _ Read) as ReadCall.
  pose proof (from_run _ _ _ _ _ _ Name) as NameCall.
  pose proof (from_run _ _ _ _ _ _ Slice) as SliceCall.
  pose proof (from_run _ _ _ _ _ _ TypeCall) as ExprCall.
  pose proof (AguaLEnvPromoteFrame.keep "cv_rd" _ _ _ _ _ eq_refl ReadCall) as R.
  pose proof (AguaLEnvPromoteFrame.keep "promote_n" _ _ _ _ _ eq_refl NameCall) as N.
  pose proof (AguaLEnvPromoteFrame.keep "promote_e" _ _ _ _ _ eq_refl ExprCall) as E.
  cbn [heap] in R, N, E.
  assert (SmallNext : PoolSmall m1).
  { exact (call_pool _ _ _ _ _ _ _ NameCall (call_pool _ _ _ _ _ _ _ ReadCall Small)). }
  destruct (AguaLEnvPromoteSlice.invocation k (W 0) f (offsetField fields) (countField fields)
    (State m1 (localsInit [])) bases (State m2 (localsInit [])) SmallNext SliceCall)
    as [Extend (fuelList & q & middle & ws & Budget & Returned & Alloc & Walk & Length & Top & Index)].
  cbn [heap] in Extend, Alloc, Walk, Index. rewrite names_zero in Walk. subst bases.
  split; [rewrite E, <- R, <- N; exact Extend|].
  exists k,fields,m0,names,m1,q,m2,types,fuelList,middle,ws.
  split; [exact Fuel|]. split; [exact (conj Read (conj Name (conj Slice TypeCall)))|].
  split; [exact Result|]. split; [exact Budget|]. split; [exact Alloc|].
  split; [exact Walk|]. split; [exact Length|].
  intros NameFit TypeFit NamesFit. rewrite E, Result.
  split; [exact NameFit|]. split; [exact TypeFit|].
  unfold hslice. exact (AguaLEnvRecCi.decode_list _ _ _ _ NamesFit Index).
Qed.

Theorem invocation fuel pointer s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_cv" [cwf;pointer] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)).
Proof. intros Small Call. exact (proj1 (typed fuel cwf pointer s values t Small Call)). Qed.

End AguaLEnvPromoteCv.
