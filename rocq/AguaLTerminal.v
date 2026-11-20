(** A returned value or interpreter error cannot fall through a sequence. *)
From ConLeche Require Import AguaL.
Import AguaL.
Unset Implicit Arguments.
Module AguaLTerminal.
Definition Terminal(r:result(signal*state)):=match r with
 |Error _=>True|Ok(Returned _,_)=>True|_=>False end.
Lemma terminal_sequence p k c tail s:Terminal(step p k c s)->step p k(Seq c tail)s=step p k c s.
Proof. cbn[step];destruct(step p k c s)as[[signal after]|error];[destruct signal|];cbn[Terminal bind];intuition. Qed.
Lemma terminal_bind r(next:state->result(signal*state)):Terminal r->
 (out<-r;;let '(q,t):=out in match q with Normal=>next t|_=>Ok(q,t)end)=r.
Proof. destruct r as[[q t]|error];[destruct q|];cbn[Terminal bind];intuition. Qed.
Lemma terminal_then p k c tail s:(forall t,Terminal(step p k tail t))->Terminal(step p k c s)\/
 (forall signal t,step p k c s=Ok(signal,t)->signal=Normal)->Terminal(step p k(Seq c tail)s).
Proof.
 intros Tail Head;cbn[step];destruct(step p k c s)as[[signal after]|error]eqn:First;cbn[bind Terminal];[|exact I].
 destruct Head as[Term|Normal].
 - unfold Terminal in Term;destruct signal;try contradiction;exact I.
 - specialize(Normal signal after eq_refl);subst signal;apply Tail.
Qed.
End AguaLTerminal.
