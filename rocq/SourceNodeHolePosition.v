(** Reverse stack coordinates retain their exact preceding suffix.
    Repeated identical holes are handled by position, without uniqueness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeHolePosition.
Lemma reverse_position:forall A(prog:list A)i h,nth_error(rev prog)i=Some h->
  exists extra tail,prog=extra++h::tail /\length tail=i.
Proof.
  intros A prog;induction prog as[|a prog IH];intros i h found.
  - destruct i;discriminate.
  - cbn[rev]in found;destruct(i<?length prog)eqn:low.
    + apply Nat.ltb_lt in low;rewrite nth_error_app1 in found by(rewrite length_rev;exact low).
      destruct(IH i h found)as[extra[tail[equal size]]];exists(a::extra),tail;split;[cbn;rewrite equal;reflexivity|exact size].
    + apply Nat.ltb_ge in low;rewrite nth_error_app2 in found by(rewrite length_rev;exact low).
      rewrite length_rev in found;destruct(i-length prog)eqn:offset;[|destruct n;discriminate].
      cbn in found;inversion found;subst h;exists[],prog;split;[reflexivity|lia].
Qed.
Lemma shorter_suffix:forall A(xs ys zs ws:list A),xs++ys=zs++ws->length ws<=length ys->
  exists extra,ys=extra++ws.
Proof.
  intros A xs;induction xs as[|a xs IH];intros ys zs ws equal bound.
  - exists zs;exact equal.
  - destruct zs as[|z zs].
    + assert(size:length((a::xs)++ys)=length ws)by(rewrite equal;reflexivity).
      rewrite length_app in size;cbn[length]in size;lia.
    + cbn in equal;injection equal as _ equal;exact(IH ys zs ws equal bound).
Qed.
Theorem owner_suffix:forall A(prog anc:list A)i h,
  nth_error(rev prog)i=Some h->length anc<=i->(exists prefix,prog=prefix++anc)->
  exists extra middle,prog=extra++h::(middle++anc) /\length(middle++anc)=i.
Proof.
  intros A prog anc i h found before[prefix suffix].
  destruct(reverse_position A prog i h found)as[extra[tail[equal size]]].
  assert(join:(extra++[h])++tail=prefix++anc)by(rewrite <-app_assoc;cbn;rewrite <-equal;exact suffix).
  destruct(shorter_suffix A(extra++[h])tail prefix anc join ltac:(lia))as[middle same].
  exists extra,middle;rewrite <-same;exact(conj equal size).
Qed.
End SourceNodeHolePosition.
Print Assumptions SourceNodeHolePosition.owner_suffix.
