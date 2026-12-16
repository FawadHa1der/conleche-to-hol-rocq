(** rom_lit has two branches. The nonzero branch allocates one limb,
    then both paths invoke intern_lit at an exact, reached call site.
    All prefix steps, including both stores and the comparison, are kept. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLPendingLqPath AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLPendingLqPath AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinLiteral.
Local Notation P := AguaCheckerSourceProgram.

Lemma lit_code : lookup P "rom_lit" = Some AguaCheckerSourceFn1454.
Proof. reflexivity. Qed.

Definition site fuel initial := Reach "intern_all_pins" fuel [] initial.
Definition Continue x fuel initial k :=
  forall outputs args s values replies t,
    site fuel initial "rom_lit" (Datatypes.S k) (Call outputs "intern_lit" args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) "intern_lit" values s = Ok (replies,t) ->
    Current x (heap s) -> Current x (heap t).

Lemma cut fuel initial k c d s r t :
  site fuel initial "rom_lit" (Datatypes.S k) (Seq c d) s ->
  step P (exec P k) (Seq c d) s = Ok (r,t) ->
  exists flag mid, step P (exec P k) c s = Ok (flag,mid) /\
    match flag with
    | Normal => site fuel initial "rom_lit" (Datatypes.S k) d mid /\
                step P (exec P k) d mid = Ok (r,t)
    | _ => Ok (flag,mid) = Ok (r,t)
    end.
Proof.
  intros Path Run. cbn [step] in Run. destruct (bind_ok Run) as [[flag mid] [A B]].
  exists flag,mid. split; [exact A|]. destruct flag; [|exact B|exact B].
  exact (conj (@Second _ _ _ _ _ _ _ _ _ _ Path A) B).
Qed.

Lemma last_call x fuel initial k outputs args results s r t :
  Continue x fuel initial k ->
  site fuel initial "rom_lit" (Datatypes.S k)
    (Seq (Call outputs "intern_lit" args) (Return results)) s ->
  step P (exec P k) (Seq (Call outputs "intern_lit" args) (Return results)) s = Ok (r,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Recur Path Run Good. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [Enter Exit]].
  destruct (bind_ok Enter) as [vs [Args Rest]].
  destruct (bind_ok Rest) as [[ws after] [Call Done]].
  injection Done as Signal Last. subst flag mid.
  destruct (bind_ok Exit) as [returned [_ Result]].
  injection Result as Flag Final. subst t. rewrite setLocs_heap.
  exact (Recur _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Args Call Good).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma walk x fuel initial k values s r t :
  Continue x fuel initial k ->
  site fuel initial "rom_lit" (Datatypes.S k) (body AguaCheckerSourceFn1454)
    (State (heap s) (localsInit values)) ->
  step P (exec P k) (body AguaCheckerSourceFn1454) (State (heap s) (localsInit values))
    = Ok (r,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Recur Path Body Good.
  cbn [AguaCheckerSourceFn1454 body] in Path,Body.
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    reduce_body Head; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Val.
  change (poolTop (heap s) = ptr) in Val. subst ptr.
  injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. injection Head as Signal Last. subst flag mid.
  clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. injection Head as Signal Last. subst flag mid.
  clear Path Body. destruct Tail as [Path Body].

  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  cbn [step] in Head. destruct (bind_ok Head) as [stop [_ BranchStep]]. clear Head.
  destruct stop.
  { destruct (bind_ok BranchStep) as [v [_ Fail]]. discriminate. }
  injection BranchStep as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  cbn [step] in Head. destruct (bind_ok Head) as [empty [Test BranchStep]]. clear Head.
  pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Test) as Chosen.
  destruct empty.
  - pose proof (last_call _ _ _ _ _ _ _ _ _ _ Recur Chosen BranchStep Good) as Kept.
    destruct flag.
    + cbn [step] in BranchStep. destruct (bind_ok BranchStep) as [[q m] [A B]].
      destruct (bind_ok A) as [vs [_ Next]].
      destruct (bind_ok Next) as [[ws u] [_ Done]].
      injection Done as Signal Last. subst q m.
      destruct (bind_ok B) as [out [_ Returned]]. discriminate.
    + injection Tail as Signal Last. subst t. exact Kept.
    + injection Tail as Signal Last. subst t. exact Kept.
  - injection BranchStep as Signal Last. subst flag mid. clear Path Body.
    destruct Tail as [Path Body].
    destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
    reduce_body Head.
    match type of Head with
    | context [bound ?index (words ?m ?array)] =>
        destruct (bound index (words m array)) eqn:Room; [|discriminate]
    end.
    injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
    destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
    reduce_body Head.
    match type of Head with
    | context [bound ?index (words ?m ?array)] =>
        destruct (bound index (words m array)); [|discriminate]
    end.
    injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
    refine (last_call _ _ _ _ _ _ _ _ _ _ Recur Path Body _).
    exact (literal x (heap s) (localsInit values 0%nat) Good Room).
Qed.

End AguaLPendingPinLiteral.
Print Assumptions AguaLPendingPinLiteral.walk.
