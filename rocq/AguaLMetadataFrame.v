(** A metadata update changes only its designated word array, preserving all
    other words, every descriptor size, bytes, and global values. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord.
Unset Implicit Arguments.
Module AguaLMetadataFrame.
Record MetadataFrame column m mf:Prop:={
 metadata_words:forall a,arr a<>column->words mf a=words m a;
 metadata_sizes:forall a,List.length(words mf a)=List.length(words m a);
 metadata_bytes:forall a,bytes mf a=bytes m a;
 metadata_globals:forall g,globals mf g=globals m g
}.
Theorem metadata_refl column m:MetadataFrame column m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem metadata_trans column a b c:MetadataFrame column a b->MetadataFrame column b c->MetadataFrame column a c.
Proof. intros[A B C D][E F G H];constructor;intros;[rewrite E,A by assumption|rewrite F,B|rewrite G,C|rewrite H,D];reflexivity. Qed.
Theorem metadata_half column m t i v:MetadataFrame column m(set32 m(tierA column t)i v).
Proof.
 constructor.
 - intros a Other;unfold set32;apply words_set64_other;intro Eq;apply(f_equal arr)in Eq;apply Other;exact Eq.
 - intro a;unfold set32;apply size_set64.
 - reflexivity.
 - reflexivity.
Qed.
End AguaLMetadataFrame.
