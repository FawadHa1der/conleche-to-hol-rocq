(** Restrict ordered physical reserved-pin meanings to an exact source slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNamesPins AguaLRomNamesAt.
Import ListNotations X64Words AguaL AguaLRomNamesPins AguaLRomNamesAt.
Unset Implicit Arguments.
Module AguaLRomNamesRange.
Theorem prefix m count:forall base names,NamesPinned m base names->NamesPinned m base(firstn count names).
Proof.
 induction count as[|count IH];intros base names Pins;[exact I|].
 destruct names as[|first rest];[exact I|].
 cbn[firstn NamesPinned]in *;split;[exact(proj1 Pins)|apply IH;exact(proj2 Pins)].
Qed.
Theorem suffix m offset:forall base names,
 NamesPinned m base names->NamesPinned m(add base(W(Z.of_nat offset)))(skipn offset names).
Proof.
 intro base;rewrite <-advance_add;revert base.
 induction offset as[|offset IH];intros base names Pins;[exact Pins|].
 destruct names as[|first rest];[exact I|].
 cbn[skipn advance];apply IH;exact(proj2 Pins).
Qed.
Theorem slice m base names offset count:
 NamesPinned m base names->NamesPinned m(add base(W(Z.of_nat offset)))(firstn count(skipn offset names)).
Proof. intro Pins;apply prefix,suffix;exact Pins. Qed.
Theorem member_append name first last:
 Syntax.Name_mem name(first++last)=orb(Syntax.Name_mem name first)(Syntax.Name_mem name last).
Proof.
 induction first as[|head rest IH];[reflexivity|].
 cbn[app Syntax.Name_mem];rewrite IH;destruct(Syntax.Name_eqb name head);reflexivity.
Qed.
End AguaLRomNamesRange.
Print Assumptions AguaLRomNamesRange.slice.
