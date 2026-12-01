(** Literal Live.begin/idle/report programs. Each read is a separate
    request; report retains the current answer while reading start.
    The interpreter permits other actors between any two requests. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePoolLive.
Unset Implicit Arguments.
Module SourceLiveCommands.
Inductive Field:=Current|Start.
Inductive Program(A:Type):Type:=
 |Return(value:A)
 |Get(field:Field)(index:nat)(next:option nat->Program A)
 |Load(field:Field)(index:nat)(next:nat->Program A)
 |Store(field:Field)(index value:nat)(next:Program A).
Arguments Return {A} _.
Arguments Get {A} _ _ _.
Arguments Load {A} _ _ _.
Arguments Store {A} _ _ _ _.
Fixpoint bind A B(program:Program A)(next:A->Program B):Program B:=
 match program with
 |Return value=>next value
 |Get field index continuation=>Get field index(fun answer=>bind A B(continuation answer)next)
 |Load field index continuation=>Load field index(fun answer=>bind A B(continuation answer)next)
 |Store field index value continuation=>Store field index value(bind A B continuation next)
 end.
Definition begin worker key time:Program unit:=Store Start worker time(Store Current worker(S key)(Return tt)).
Definition idle worker:Program unit:=Store Current worker 0(Return tt).
Fixpoint reportLoop now remaining index(summary:SourcePoolLive.Summary):Program SourcePoolLive.Summary:=
 match remaining with
 |0=>Return summary
 |S rest=>Load Current index(fun current=>match current with
   |S key=>Get Start index(fun start=>reportLoop now rest(S index)
      (SourcePoolLive.add(S key)(match start with Some time=>time|None=>now end)summary))
   |0=>reportLoop now rest(S index)summary end)
 end.
Definition report now count label:=bind SourcePoolLive.Summary(list nat)
 (reportLoop now count 0 SourcePoolLive.empty)
 (fun summary=>Return(SourcePoolLive.render now count label summary)).
End SourceLiveCommands.
