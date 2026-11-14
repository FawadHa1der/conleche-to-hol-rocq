(** The source owner reply and its exact byte/index/ok acceptance guard.
    ORes carries the same proof field as the source; owner constructors must
    establish it from their executed operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerReply.
Fixpoint sameBytes(a b:list nat):bool:=match a,b with
 |[],[]=>true|x::xs,y::ys=>(x=?y)&&sameBytes xs ys|_,_=>false end.
Theorem same_bytes a b:sameBytes a b=true<->a=b.
Proof.
 revert b;induction a as[|x xs IH];intros[|y ys];cbn[sameBytes];try(split;[discriminate|intro E;discriminate]).
 - split;intro;reflexivity.
 - rewrite Bool.andb_true_iff,Nat.eqb_eq,IH;split;[intros[-> ->];reflexivity|intro E;inversion E;auto].
Qed.
Record ORes A(Q:nat->list nat->A->Prop):=mkORes{
 chunk:nat;bytes:list nat;ok:bool;value:A;sound:ok=true->Q chunk bytes value}.
Arguments chunk{A Q}_ . Arguments bytes{A Q}_ . Arguments ok{A Q}_ . Arguments value{A Q}_ .
Definition accept A Q(bs:list(list nat))i(x:ORes A Q):=
 ok x&&(chunk x=?i)&&(match nth_error bs i with Some b=>sameBytes(bytes x)b|None=>false end).
Definition choose A Q bs i(dflt:forall i,option{v:A|forall b,Q i b v})(reply:option(ORes A Q)):option A:=
 match reply with
 |None=>match dflt i with Some v=>Some(proj1_sig v)|None=>None end
 |Some x=>if accept A Q bs i x then Some(value x)else None end.
Theorem choose_sound A Q bs i dflt reply b v:nth_error bs i=Some b->choose A Q bs i dflt reply=Some v->Q i b v.
Proof.
 intros Found Run;destruct reply as[x|];cbn[choose]in Run.
 - destruct(accept A Q bs i x)eqn:Accepted;[|discriminate];injection Run as Equal;subst v.
   unfold accept in Accepted;rewrite Found in Accepted;apply Bool.andb_true_iff in Accepted as[Both Bytes];apply Bool.andb_true_iff in Both as[OK Index].
   apply Nat.eqb_eq in Index;apply same_bytes in Bytes;pose proof(sound A Q x OK)as Proof;rewrite Index,Bytes in Proof;exact Proof.
 - destruct(dflt i)as[[x Proof]|];[|discriminate];injection Run as Equal;subst v;apply Proof.
Qed.
End ExportOwnerReply.
Print Assumptions ExportOwnerReply.choose_sound.
