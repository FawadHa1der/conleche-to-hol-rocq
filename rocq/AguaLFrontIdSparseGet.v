(** Complete sparse getter execution uses the proved actual memo finder.
    A successful lookup must be a hit and returns its physically loaded value. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdSparseGet.
Local Opaque U W evalBin add mul eqb.
Theorem front_id_get_sparse_body p fuel array counter schema findName s r final :
  lookup p findName=Some (exactMemoFind schema) ->
  U (readWord (heap s) (tier0 1) counter)<=U (locals s 0) ->
  step p (exec p fuel) (frontIdGetBody array counter (memoArray schema) findName) s=Ok(r,final) ->
  heap final=heap s /\ locals s 0<>W 18446744073709551615 /\
  exists slot steps,memoFindModel schema (heap s) (locals s 0) (W 0)=[W 1;slot;steps] /\
    r=Returned [memoValue schema (heap s) slot].
Proof.
  intros Lookup Outside Run;unfold frontIdGetBody in Run;cbn [step evalArgs evalC evalE evalCmp bind] in Run.
  destruct (ld64 (heap s) (tier0 1) counter) as [size|error] eqn:Size;cbn [bind evalCmp] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Size) as Count.
  assert (Beyond:(U (locals s 0) <? U size)=false) by (apply Z.ltb_ge;rewrite <-Count;exact Outside).
  rewrite Beyond in Run;cbn [bind] in Run.
  destruct (eqb (locals s 0) (W 18446744073709551615)) eqn:NotTomb;cbn [bind] in Run;[discriminate|].
  destruct (invoke p (exec p fuel) findName [locals s 0;W 0] s) as [[found after]|error] eqn:Find;
    cbn [bind] in Run;[|discriminate].
  destruct (memo_find_invoke p findName schema fuel s (locals s 0) (W 0) found after Lookup Find)
    as [Model [State Nonempty]];subst after.
  pose proof (memo_probe_outcome (words (heap s) (tier0 (memoArray schema))) (locals s 0) (W 0)
    (memoStamp schema (heap s)) (memoBase schema (heap s)) (memoCount schema (heap s))
    (memoHome (locals s 0) (W 0) (memoCount schema (heap s))) (W 0)) as Outcome.
  fold (memoFindModel schema (heap s) (locals s 0) (W 0)) in Outcome;rewrite <-Model in Outcome.
  destruct Outcome as [Empty|[slot [steps [Miss|Hit]]]];[contradiction| |].
  - rewrite Miss in Run;cbn [setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind] in Run.
    rewrite X64Words.eqb_refl in Run;cbn [bind step evalE] in Run;discriminate.
  - rewrite Hit in Run,Model;cbn [setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind] in Run.
    change (eqb (W 1) (W 0)) with false in Run;cbn [bind evalArgs evalE setLocs setLoc locals Nat.eqb hd tl heap] in Run.
    change (evalBin BAdd (evalBin BMul slot (W 4)) (W 3)) with (add (mul slot (W 4)) (W 3)) in Run.
    cbn [heap setLoc setLocs] in Run.
    destruct (ld64 (heap s) (tier0 (memoArray schema)) (add (mul slot (W 4)) (W 3))) as [value|error] eqn:Read;
      cbn [bind] in Run;[|discriminate].
    injection Run as Signal Output;subst r final;split;[reflexivity|];split;[apply eqb_false;exact NotTomb|].
    exists slot,steps;split;[symmetry;exact Model|].
    unfold memoValue;rewrite (front_id_ld64 _ _ _ _ Read);reflexivity.
Qed.
Theorem front_id_get_sparse_invoke p fuel name array counter schema findName s i values final :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  U (readWord (heap s) (tier0 1) counter)<=U i ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  final=s /\ i<>W 18446744073709551615 /\
  exists slot steps,memoFindModel schema (heap s) i (W 0)=[W 1;slot;steps] /\
    values=[memoValue schema (heap s) slot].
Proof.
  intros Get Find Outside Run;apply invoke_body with (fd:=exactFrontIdGet array counter (memoArray schema) findName) in Run;[|exact Get].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontIdGetBody array counter (memoArray schema) findName)
    (State (heap s) (localsInit [i]))=Ok(r,last)) in Body.
  destruct (front_id_get_sparse_body p fuel array counter schema findName (State (heap s) (localsInit [i])) r last Find Outside Body)
    as [Memory [NotTomb [slot [steps [Model Signal]]]]].
  split;[rewrite Memory in Output;destruct s;exact Output|];split;[exact NotTomb|].
  exists slot,steps;split;[exact Model|subst r;exact Values].
Qed.
Print Assumptions front_id_get_sparse_invoke.
End AguaLFrontIdSparseGet.
