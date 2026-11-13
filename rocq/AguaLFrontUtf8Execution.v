(** Successful execution of every actual UTF-8 emitter branch refines
    the word model.  Bounds are obtained from the real guards/stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLFrontUtf8Code AguaLFrontUtf8Model.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLFrontUtf8Code AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Execution.
Local Opaque U W add sub.
Lemma utf8_writes_two m tier q base a b : utf8Writes m tier q base [a;b]=
  set64 (set64 m (tierA 0 tier) (sub q base) a) (tierA 0 tier) (sub (add q (W 1)) base) b.
Proof. reflexivity. Qed.
Lemma utf8_writes_three m tier q base a b c : utf8Writes m tier q base [a;b;c]=
  set64 (set64 (set64 m (tierA 0 tier) (sub q base) a) (tierA 0 tier) (sub (add q (W 1)) base) b)
    (tierA 0 tier) (sub (add q (W 2)) base) c.
Proof. cbn [utf8Writes];rewrite add_assoc;reflexivity. Qed.
Lemma utf8_writes_four m tier q base a b c d : utf8Writes m tier q base [a;b;c;d]=
  set64 (set64 (set64 (set64 m (tierA 0 tier) (sub q base) a) (tierA 0 tier) (sub (add q (W 1)) base) b)
    (tierA 0 tier) (sub (add q (W 2)) base) c)
    (tierA 0 tier) (sub (add q (W 3)) base) d.
Proof. cbn [utf8Writes];rewrite !add_assoc;reflexivity. Qed.
Theorem utf8_put_body p k s signal final :
  step p k utf8PutBody s=Ok(signal,final) ->
  exists advanced,signal=Returned[advanced] /\
    utf8PutModel (heap s) (locals s 0) (locals s 1) (locals s 2)=Some(advanced,heap final).
Proof.
  intro Run.
  cbn [utf8PutBody utf8Arm1 utf8Arm2 utf8Arm3 utf8Arm4 utf8Guard utf8Index utf8Byte
    utf8Lead utf8Tail utf8Return step evalC evalE evalArgs evalCmp evalBin bind
    setLoc setHeap locals heap Nat.eqb] in Run.
  unfold utf8PutModel,utf8Words;cbn in Run|-*.
  repeat match type of Run with
  | context [if ?test then _ else _] => destruct test eqn:?;cbn [step evalC evalE evalArgs evalCmp evalBin bind setLoc setHeap locals heap Nat.eqb] in Run;try discriminate
  end.
  all: injection Run as Signal Output;subst signal final;
    eexists;split;[reflexivity|];
    repeat match goal with H:?x=true |- _ => progress rewrite H
      | H:?x=false |- _ => progress rewrite H end;
    cbn [utf8LeadWord utf8TailWord evalBin List.length Z.of_nat Z.sub];
    rewrite ?add_zero,?utf8_writes_three,?utf8_writes_four;
    cbn [utf8Writes];
    unfold utf8LeadWord,utf8TailWord;cbn [evalBin];cbn;
    repeat match goal with H:?x=true |- _ => progress rewrite H
      | H:?x=false |- _ => progress rewrite H end;
    reflexivity.
Qed.
Theorem utf8_put_invoke p fuel name s top count cp values final :
  lookup p name=Some exactUtf8Put ->
  invoke p (exec p fuel) name [top;count;cp] s=Ok(values,final) ->
  locals final=locals s /\ exists advanced,values=[advanced] /\
    utf8PutModel (heap s) top count cp=Some(advanced,heap final).
Proof.
  intros Lookup Run;apply invoke_body with (fd:=exactUtf8Put) in Run;[|exact Lookup].
  destruct Run as [signal [last [Body [Values Final]]]];destruct fuel as [|fuel];[discriminate|].
  change(step p (exec p fuel) utf8PutBody (State (heap s) (localsInit[top;count;cp]))=Ok(signal,last)) in Body.
  destruct (utf8_put_body p (exec p fuel) (State (heap s) (localsInit[top;count;cp])) signal last Body)
    as [advanced [Signal Model]].
  subst signal final;split;[reflexivity|exists advanced;split;[exact Values|exact Model]].
Qed.
Print Assumptions utf8_put_invoke.
End AguaLFrontUtf8Execution.
