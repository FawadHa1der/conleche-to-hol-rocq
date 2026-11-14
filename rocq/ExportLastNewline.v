(** The source backward last-newline search used by the owner reader. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportLastNewline.
Fixpoint below(b:list nat)i:=match i with
 |0=>None|S i=>if nth i b 0=?10 then Some i else below b i end.
Definition Valid b i result:Prop:=match result with
 |None=>forall j,j<i->nth j b 0<>10
 |Some k=>k<i/\nth k b 0=10/\forall j,k<j<i->nth j b 0<>10 end.
Theorem correct b i:Valid b i(below b i).
Proof.
 induction i as[|i IH];[cbn[Valid below];intros;lia|].
 cbn[below];destruct(nth i b 0=?10)eqn:Byte.
 - apply Nat.eqb_eq in Byte;cbn[Valid];split;[lia|split;[exact Byte|intros;lia]].
 - apply Nat.eqb_neq in Byte;destruct(below b i)as[k|];cbn[Valid]in IH|-*.
   + destruct IH as[Bound[Found After]];split;[lia|split;[exact Found|]].
     intros j Range;destruct(Nat.eq_dec j i);[subst;exact Byte|apply After;lia].
   + intros j Bound;destruct(Nat.eq_dec j i);[subst;exact Byte|apply IH;lia].
Qed.
Lemma in_position A(xs:list A)x default:In x xs->exists j,j<length xs/\nth j xs default=x.
Proof.
 induction xs as[|a xs IH];intro Member;[contradiction|];destruct Member as[Equal|Member].
 - exists 0;split;[cbn;lia|exact Equal].
 - destruct(IH Member)as[j[Bound Found]];exists(S j);split;[cbn;lia|exact Found].
Qed.
Lemma nth_skip A k(xs:list A)j default:nth j(skipn k xs)default=nth(k+j)xs default.
Proof.
 revert xs;induction k as[|k IH];intros[|x xs];cbn[skipn Nat.add nth];try reflexivity.
 - destruct j;reflexivity.
 - apply IH.
Qed.
Theorem no_newline b:below b(length b)=None->~In 10 b.
Proof.
 intro NoneFound;pose proof(correct b(length b))as V;rewrite NoneFound in V;unfold Valid in V.
 intro Member;destruct(in_position _ b 10 0 Member)as[j[Bound Found]];exact(V j Bound Found).
Qed.
Theorem split b k:below b(length b)=Some k->
 k<length b/\nth k b 0=10/\~In 10(skipn(S k)b)/\firstn(S k)b++skipn(S k)b=b.
Proof.
 intro Found;pose proof(correct b(length b))as V;rewrite Found in V;destruct V as[Bound[Byte After]].
 split;[exact Bound|split;[exact Byte|split;[|apply firstn_skipn]]].
 intro Member;destruct(in_position _ (skipn(S k)b)10 0 Member)as[j[Range Equal]].
 rewrite length_skipn in Range;rewrite nth_skip in Equal;apply(After(S k+j));[lia|exact Equal].
Qed.
End ExportLastNewline.
Print Assumptions ExportLastNewline.split.
