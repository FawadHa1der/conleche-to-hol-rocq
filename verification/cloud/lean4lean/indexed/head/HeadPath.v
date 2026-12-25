(** Paths of actual forwarding steps. A path can expose a name already
    active on its own stack, even as the pending word grows forever. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Section Path.
Variable env:environment.
Inductive path : list name -> list name -> list name -> Prop :=
| stay w : path w [] w
| move n t u ds r : read env n=Some (Forward u) -> path (u++t) ds r ->
    path (n::t) (n::ds) r.

Definition infinite w := forall k,exists ds,scan env k w=Some (ds,Spent).
Definition final r :=
  match r with
  | []=>True
  | n::_=>match read env n with Some (Forward _)=>False | _=>True end
  end.
Definition summary := (list name * list name)%type.
Definition correct w (answer:option summary) :=
  match answer with
  | Some (ds,r)=>path w ds r /\ final r
  | None=>infinite w
  end.
End Path.
