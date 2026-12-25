//! `Hashtbl.hash` of a string and of an integer (OCaml's runtime/hash.c), for
//! the places where the order of an OCaml hash table is output: the tags of a
//! polymorphic variant, a GenType module, the imports of a JavaScript file.

/// `caml_hash_mix_uint32`. O(1).
pub fn ocaml_hash_mix_uint32(mut h: u32, mut d: u32) -> u32 {
    d = d.wrapping_mul(0xcc9e2d51);
    d = d.rotate_left(15);
    d = d.wrapping_mul(0x1b873593);
    h ^= d;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe6546b64)
}

/// `FINAL_MIX`. O(1).
pub fn ocaml_hash_final_mix(mut h: u32) -> u32 {
    h ^= h >> 16;
    h = h.wrapping_mul(0x85ebca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2ae35);
    h ^= h >> 16;
    h
}

/// `Hashtbl.hash` of a string. O(bytes), no allocation.
pub fn ocaml_hashtbl_hash_string(s: &str) -> u32 {
    let words = s.as_bytes().chunks_exact(4);
    let rest = words.remainder();
    let mut h = 0;
    for word in words {
        h = ocaml_hash_mix_uint32(h, u32::from_le_bytes([word[0], word[1], word[2], word[3]]));
    }
    if !rest.is_empty() {
        let mut word = [0; 4];
        word[..rest.len()].copy_from_slice(rest);
        h = ocaml_hash_mix_uint32(h, u32::from_le_bytes(word));
    }
    ocaml_hash_final_mix(h ^ s.len() as u32) & 0x3fff_ffff
}
