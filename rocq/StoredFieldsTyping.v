(** The stored field grading is obtained from actual telescope denotation
    and its universe bound. Conversely positive stored grading supplies the
    bound used by the primitive indexed constructor operator. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  TupleTower StoredLfpDatum SourceRawTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFieldsTyping.
Module D:=StoredLfpDatum.
Section Typing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:D.Data V.
Local Abbreviation cval:=(D.frozenValues datum).
Local Abbreviation env:=(D.frozenEnv datum).
Lemma graded:forall fs w psi rho,SourceRawTelescope.Good cval env psi fs rho->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env psi rho fs)->D.FieldsOk C M H datum w psi rho fs.
Proof.
  induction fs;intros w psi rho good bound;[exact I|].
  destruct good as[hw[ht rest]],bound as[ha tail];split;[exact hw|split;[exact ht|split;[intro;exact ha|]]].
  intros x hx;exact(IHfs w psi(push x rho)(rest x hx)(tail x hx)).
Qed.
Lemma bound:forall fs w psi rho,w<>0->D.FieldsOk C M H datum w psi rho fs->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env psi rho fs).
Proof.
  induction fs;intros w psi rho positive graded;[exact I|].
  destruct graded as[hw[ht[hbound rest]]];split;[exact(hbound positive)|].
  intros x hx;exact(IHfs w psi(push x rho)positive(rest x hx)).
Qed.
End Typing.
End StoredFieldsTyping.
Print Assumptions StoredFieldsTyping.graded.
