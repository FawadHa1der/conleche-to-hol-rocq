(** FBase's exact value projections: sharded name lookup, bounded visibility,
    deferred slot contents and last-installed table selection. The hashData
    observation is a parameter; native hashing and thunk blocking are separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredBase.
Definition Entry:=(nat*(nat*nat))%type.
Definition BaseIdx:=list(list(Name*Entry)).
Definition Slots:=list(list ConstantInfo*list ProjTable).
Definition shard(hash:Name->nat)n m:=Nat.modulo(Nat.shiftr(hash n)32)m.
Fixpoint get(entries:list(Name*Entry))n:=match entries with
 |[]=>None|(key,v)::rest=>if Name_eqb key n then Some v else get rest n end.
Definition baseGet hash(B:BaseIdx)n:=match nth_error B(shard hash n(length B))with
 |None=>None|Some entries=>get entries n end.
Definition slotGet(S:Slots)k j:=match nth_error S k with None=>None|Some(cs,_)=>nth_error cs j end.
Definition slotTables(S:Slots)k:=option_map snd(nth_error S k).
Fixpoint lastTable n(ts:list ProjTable):=match ts with
 |[]=>None|t::rest=>match lastTable n rest with
   |Some out=>Some out|None=>if Name_eqb(pt_structName t)n then Some t else None end end.
Definition find hash B S below n:=match baseGet hash B n with
 |None=>None|Some(c,(k,j))=>if c<?below then slotGet S k j else None end.
Definition findTable hash B S below n:=match baseGet hash B n with
 |None=>None|Some(c,(k,_))=>if c<?below then
   match slotTables S k with None=>None|Some ts=>lastTable n ts end else None end.
Definition BaseInj hash B:=forall n m c x y,baseGet hash B n=Some(c,x)->baseGet hash B m=Some(c,y)->n=m.
Theorem slot_get_source S k j:slotGet S k j=
 if k<?length S then nth_error(fst(nth k S([],[])))j else None.
Proof.
 unfold slotGet;destruct(nth_error S k)as[[cs ts]|]eqn:Found.
 - assert(Bound:k<length S)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Inside:(k<?length S)=true)by(apply Nat.ltb_lt;exact Bound).
   apply nth_error_nth with(d:=([],[]))in Found;rewrite Inside,Found;reflexivity.
 - apply nth_error_None in Found;assert(Outside:(k<?length S)=false)by(apply Nat.ltb_ge;exact Found);rewrite Outside;reflexivity.
Qed.
Theorem slot_tables_source S k:slotTables S k=
 if k<?length S then Some(snd(nth k S([],[])))else None.
Proof.
 unfold slotTables;destruct(nth_error S k)as[[cs ts]|]eqn:Found.
 - assert(Bound:k<length S)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Inside:(k<?length S)=true)by(apply Nat.ltb_lt;exact Bound).
   apply nth_error_nth with(d:=([],[]))in Found;rewrite Inside,Found;reflexivity.
 - apply nth_error_None in Found;assert(Outside:(k<?length S)=false)by(apply Nat.ltb_ge;exact Found);rewrite Outside;reflexivity.
Qed.
Theorem zero_find hash B S n:find hash B S 0 n=None.
Proof. unfold find;destruct(baseGet hash B n)as[[c[k j]]|];[destruct c|];reflexivity. Qed.
Theorem zero_table hash B S n:findTable hash B S 0 n=None.
Proof. unfold findTable;destruct(baseGet hash B n)as[[c[k j]]|];[destruct c|];reflexivity. Qed.
Lemma last_append n xs ys:lastTable n(xs++ys)=match lastTable n ys with Some t=>Some t|None=>lastTable n xs end.
Proof.
 induction xs as[|x xs IH];cbn[lastTable app];[destruct(lastTable n ys);reflexivity|].
 rewrite IH;destruct(lastTable n ys), (lastTable n xs);reflexivity.
Qed.
Theorem last_reverse n ts:lastTable n ts=find_table(rev ts)n.
Proof.
 induction ts as[|t ts IH];[reflexivity|].
 cbn[lastTable rev];rewrite IH.
 assert(App:forall xs ys,find_table(xs++ys)n=match find_table xs n with Some t=>Some t|None=>find_table ys n end).
 {intro xs;induction xs;intro ys;cbn[find_table app];[reflexivity|destruct(Name_eqb(pt_structName a)n);[reflexivity|apply IHxs]]. }
 rewrite App;cbn[find_table];destruct(find_table(rev ts)n);reflexivity.
Qed.
End SourceDeferredBase.
Print Assumptions SourceDeferredBase.slot_get_source.
Print Assumptions SourceDeferredBase.last_reverse.
