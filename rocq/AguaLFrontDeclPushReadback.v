(** Exact readback of the eight declaration fields, the updated count, and
    every previous row. The real append guards supply all address bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPushReadback.
Definition declPayloadMemory m count kind name ps pc ty value hint height:=
 let m:=set64 m(tier0 67)(declField count 0)kind in
 let m:=set64 m(tier0 67)(declField count 1)name in
 let m:=set64 m(tier0 67)(declField count 2)ps in
 let m:=set64 m(tier0 67)(declField count 3)pc in
 let m:=set64 m(tier0 67)(declField count 4)ty in
 let m:=set64 m(tier0 67)(declField count 5)value in
 let m:=set64 m(tier0 67)(declField count 6)hint in
 set64 m(tier0 67)(declField count 7)height.
Local Opaque U W add mul.
Theorem decl_push_payload m count kind name ps pc ty value hint height:
 declPushMemory m count kind name ps pc ty value hint height=
 set64(declPayloadMemory m count kind name ps pc ty value hint height)(tier0 67)(W 0)(add count(W 1)).
Proof. unfold declPushMemory,declPayloadMemory,declField;rewrite add_zero;reflexivity. Qed.
Theorem decl_push_field m count kind name ps pc ty value hint height field:
 U count<1152921504606846976->0<=field<8->
 U(add(declRowBase count)(W 8))<=U(len64 m(tier0 67))->
 readWord(declPushMemory m count kind name ps pc ty value hint height)(tier0 67)(declField count field)=
 nth(Z.to_nat field)[kind;name;ps;pc;ty;value;hint;height](W 0).
Proof.
 intros Small Field Room;rewrite decl_push_payload,read_word_set64_index.
 2:{ intro Same;apply(decl_field_header count field Small ltac:(lia));symmetry;exact Same. }
 assert(Different:forall f g,0<=f<8->0<=g<8->f<>g->declField count f<>declField count g).
 { intros f g F G Ne;apply decl_field_distinct;try assumption;right;exact Ne. }
 assert(Inside:forall f,0<=f<8->bound(declField count f)(words m(tier0 67))=true).
 { intros f F;exact(decl_field_room m count f Small F Room). }
 assert(Cases:field=0\/field=1\/field=2\/field=3\/field=4\/field=5\/field=6\/field=7)by lia.
 destruct Cases as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
 unfold declPayloadMemory;
 repeat rewrite read_word_set64_index by(apply Different;lia);
 (rewrite read_word_here;[reflexivity|unfold bound;repeat rewrite size_set64;apply Inside;lia]).
Qed.
Theorem decl_push_count m count kind name ps pc ty value hint height:
 U(len64 m(tier0 67))<>0->
 readWord(declPushMemory m count kind name ps pc ty value hint height)(tier0 67)(W 0)=add count(W 1).
Proof.
 intro Nonempty;rewrite decl_push_payload;apply read_word_here;unfold declPayloadMemory,bound;
 repeat rewrite size_set64;change(U(W 0))with 0;apply Z.ltb_lt.
 destruct(words m(tier0 67))eqn:Words;[unfold len64 in Nonempty;rewrite Words in Nonempty;contradiction|cbn[List.length];lia].
Qed.
Theorem decl_push_old_field m count kind name ps pc ty value hint height old field:
 U count<1152921504606846976->U old<U count->0<=field<8->
 readWord(declPushMemory m count kind name ps pc ty value hint height)(tier0 67)(declField old field)=
 readWord m(tier0 67)(declField old field).
Proof.
 intros Small Older Field;rewrite decl_push_payload,read_word_set64_index.
 2:{ intro Same;apply(decl_field_header old field ltac:(lia)ltac:(lia));symmetry;exact Same. }
 assert(Different:forall f,0<=f<8->declField count f<>declField old field).
 { intros f F;apply decl_field_distinct;try lia;left;intro Same;subst old;lia. }
 unfold declPayloadMemory;repeat rewrite read_word_set64_index by(apply Different;lia);reflexivity.
Qed.
End AguaLFrontDeclPushReadback.
Print Assumptions AguaLFrontDeclPushReadback.decl_push_field.
Print Assumptions AguaLFrontDeclPushReadback.decl_push_old_field.
