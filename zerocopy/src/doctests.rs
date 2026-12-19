// SPDX-License-Identifier: BSD-2-Clause OR Apache-2.0 OR MIT
//
// Copyright 2025 The Fuchsia Authors
//
// Licensed under the 2-Clause BSD License <LICENSE-BSD or
// https://opensource.org/license/bsd-2-clause>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![cfg(feature = "derive")] // Required for derives on `SliceDst`
#![allow(dead_code, missing_docs, missing_debug_implementations, missing_copy_implementations)]

//! Our UI test framework, built on the `trybuild` crate, does not support
//! testing for post-monomorphization errors. Instead, we use doctests, which
//! are able to test for post-monomorphization errors.

use crate::*;

#[derive(KnownLayout, FromBytes, IntoBytes, Immutable)]
#[repr(C)]
pub struct SliceDst<T, U> {
    pub t: T,
    pub u: [U],
}

#[allow(clippy::must_use_candidate, clippy::missing_inline_in_public_items, clippy::todo)]
impl<T: FromBytes + IntoBytes, U: FromBytes + IntoBytes> SliceDst<T, U> {
    pub fn new() -> &'static SliceDst<T, U> {
        todo!()
    }

    pub fn new_mut() -> &'static mut SliceDst<T, U> {
        todo!()
    }
}

/// We require that the alignment of the destination type is not larger than the
/// alignment of the source type.
///
/// ```compile_fail,E0080
/// let increase_alignment: &u16 = zerocopy::transmute_ref!(&[0u8; 2]);
/// ```
///
/// ```compile_fail,E0080
/// let mut src = [0u8; 2];
/// let increase_alignment: &mut u16 = zerocopy::transmute_mut!(&mut src);
/// ```
///
/// ```compile_fail,E0080
/// let increase_alignment: &u16 = zerocopy::try_transmute_ref!(&[0u8; 2]).unwrap();
/// ```
///
/// ```compile_fail,E0080
/// let mut src = [0u8; 2];
/// let increase_alignment: &mut u16 = zerocopy::try_transmute_mut!(&mut src).unwrap();
/// ```
enum TransmuteRefMutAlignmentIncrease {}

/// We require that the size of the destination type is not larger than the size
/// of the source type.
///
/// ```compile_fail,E0080
/// let increase_size: &[u8; 2] = zerocopy::transmute_ref!(&0u8);
/// ```
///
/// ```compile_fail,E0080
/// let mut src = 0u8;
/// let increase_size: &mut [u8; 2] = zerocopy::transmute_mut!(&mut src);
/// ```
///
/// ```compile_fail,E0080
/// let increase_size: &[u8; 2] = zerocopy::try_transmute_ref!(&0u8).unwrap();
/// ```
///
/// ```compile_fail,E0080
/// let mut src = 0u8;
/// let increase_size: &mut [u8; 2] = zerocopy::try_transmute_mut!(&mut src).unwrap();
/// ```
enum TransmuteRefMutSizeIncrease {}

/// We require that the size of the destination type is not smaller than the
/// size of the source type.
///
/// ```compile_fail,E0080
/// let decrease_size: &u8 = zerocopy::transmute_ref!(&[0u8; 2]);
/// ```
///
/// ```compile_fail,E0080
/// let mut src = [0u8; 2];
/// let decrease_size: &mut u8 = zerocopy::transmute_mut!(&mut src);
/// ```
///
/// ```compile_fail,E0080
/// let decrease_size: &u8 = zerocopy::try_transmute_ref!(&[0u8; 2]).unwrap();
/// ```
///
/// ```compile_fail,E0080
/// let mut src = [0u8; 2];
/// let decrease_size: &mut u8 = zerocopy::try_transmute_mut!(&mut src).unwrap();
/// ```
enum TransmuteRefMutSizeDecrease {}

/// It's not possible in the general case to increase the trailing slice offset
/// during a reference transmutation - some pointer metadata values would not be
/// supportable, and so such a transmutation would be fallible.
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &SliceDst<u8, u8> = SliceDst::new();
/// let increase_offset: &SliceDst<[u8; 2], u8> = zerocopy::transmute_ref!(src);
/// ```
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &mut SliceDst<u8, u8> = SliceDst::new_mut();
/// let increase_offset: &mut SliceDst<[u8; 2], u8> = zerocopy::transmute_mut!(src);
/// ```
enum TransmuteRefMutDstOffsetIncrease {}

/// Reference transmutes are not possible when the difference between the source
/// and destination types' trailing slice offsets is not a multiple of the
/// destination type's trailing slice element size.
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &SliceDst<[u8; 3], [u8; 2]> = SliceDst::new();
/// let _: &SliceDst<[u8; 2], [u8; 2]> = zerocopy::transmute_ref!(src);
/// ```
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &mut SliceDst<[u8; 3], [u8; 2]> = SliceDst::new_mut();
/// let _: &mut SliceDst<[u8; 2], [u8; 2]> = zerocopy::transmute_mut!(src);
/// ```
enum TransmuteRefMutDstOffsetNotMultiple {}

/// Reference transmutes are not possible when the source's trailing slice
/// element size is not a multiple of the destination's.
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &SliceDst<(), [u8; 3]> = SliceDst::new();
/// let _: &SliceDst<(), [u8; 2]> = zerocopy::transmute_ref!(src);
/// ```
///
/// ```compile_fail,E0080
/// use zerocopy::doctests::SliceDst;
/// let src: &mut SliceDst<(), [u8; 3]> = SliceDst::new_mut();
/// let _: &mut SliceDst<(), [u8; 2]> = zerocopy::transmute_mut!(src);
/// ```
enum TransmuteRefMutDstElemSizeNotMultiple {}

/// ```compile_fail,E0277
/// use zerocopy::*;
///
/// #[derive(FromBytes, IntoBytes, Unaligned)]
/// #[repr(transparent)]
/// struct Foo<T>(T);
///
/// const _: () = unsafe {
///     impl_or_verify!(T => TryFromBytes for Foo<T>);
///     impl_or_verify!(T => FromZeros for Foo<T>);
///     impl_or_verify!(T => FromBytes for Foo<T>);
///     impl_or_verify!(T => IntoBytes for Foo<T>);
///     impl_or_verify!(T => Unaligned for Foo<T>);
/// };
/// ```
enum InvalidImplOrVerify {}

/// `static_assert_tuple_struct!` accepts a tuple struct which has no padding,
/// and whose fields are listed with their types.
///
/// ```
/// use zerocopy::*;
///
/// struct Pair(u8, u8);
/// static_assert_tuple_struct!(Pair(u8, u8));
///
/// struct Quad(u8, [u8; 2], u8, [u8; 4]);
/// type Two = [u8; 2];
/// type Four = [u8; 4];
/// static_assert_tuple_struct!(Quad(u8, Two, u8, Four));
/// ```
///
/// It rejects a list which omits a field.
///
/// ```compile_fail,E0063
/// use zerocopy::*;
///
/// struct Pair(u8, ());
/// static_assert_tuple_struct!(Pair(u8));
/// ```
///
/// It rejects a list which has more types than the struct has fields.
///
/// ```compile_fail,E0026
/// use zerocopy::*;
///
/// struct Pair(u8, u8);
/// static_assert_tuple_struct!(Pair(u8, u8, u8));
/// ```
///
/// It rejects a list which gives a field the wrong type.
///
/// ```compile_fail,E0308
/// use zerocopy::*;
///
/// struct Pair(u8, u8);
/// static_assert_tuple_struct!(Pair(u8, i8));
/// ```
///
/// It rejects a field whose type only dereferences to the listed type.
///
/// ```compile_fail,E0308
/// use core::ops::{Deref, DerefMut};
///
/// use zerocopy::*;
///
/// struct Wrapper(u8);
/// impl Deref for Wrapper {
///     type Target = u8;
///     fn deref(&self) -> &u8 {
///         &self.0
///     }
/// }
/// impl DerefMut for Wrapper {
///     fn deref_mut(&mut self) -> &mut u8 {
///         &mut self.0
///     }
/// }
///
/// struct Pair(u8, Wrapper);
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects a field whose type is only a subtype of the listed type.
///
/// ```compile_fail,E0308
/// use core::marker::PhantomData;
///
/// use zerocopy::*;
///
/// type Subtype = PhantomData<for<'a> fn(&'a ())>;
/// type Supertype = PhantomData<fn(&'static ())>;
///
/// struct Pair(u8, Subtype);
/// static_assert_tuple_struct!(Pair(u8, Supertype));
/// ```
///
/// It rejects a listed type which is only a subtype of its field's type.
///
/// ```compile_fail,E0308
/// use core::marker::PhantomData;
///
/// use zerocopy::*;
///
/// type Subtype = PhantomData<for<'a> fn(&'a ())>;
/// type Supertype = PhantomData<fn(&'static ())>;
///
/// struct Pair(u8, Supertype);
/// static_assert_tuple_struct!(Pair(u8, Subtype));
/// ```
///
/// It rejects a field which is not `Immutable`, `FromBytes`, and `IntoBytes`.
///
/// ```compile_fail,E0277
/// use zerocopy::*;
///
/// struct Pair(u8, bool);
/// static_assert_tuple_struct!(Pair(u8, bool));
/// ```
///
/// It rejects a struct which has padding.
///
/// ```compile_fail,E0277
/// use zerocopy::*;
///
/// struct Pair(u8, u16);
/// static_assert_tuple_struct!(Pair(u8, u16));
/// ```
///
/// It rejects a struct which has a field that is not visible.
///
/// ```compile_fail,E0616
/// use zerocopy::*;
///
/// mod inner {
///     pub struct Pair(pub u8, u8);
/// }
/// use inner::Pair;
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects such a struct even if it dereferences to a tuple.
///
/// ```compile_fail,E0451
/// use zerocopy::*;
///
/// mod inner {
///     pub struct Pair(pub u8, u8);
///
///     impl core::ops::Deref for Pair {
///         type Target = (u8, u8);
///         fn deref(&self) -> &(u8, u8) {
///             &(0, 0)
///         }
///     }
///     impl core::ops::DerefMut for Pair {
///         fn deref_mut(&mut self) -> &mut (u8, u8) {
///             unimplemented!()
///         }
///     }
/// }
/// use inner::Pair;
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects a struct which is not a tuple struct.
///
/// ```compile_fail,E0026
/// use zerocopy::*;
///
/// struct Pair {
///     a: u8,
///     b: u8,
/// }
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects a tuple.
///
/// ```compile_fail,E0071
/// use zerocopy::*;
///
/// type Pair = (u8, u8);
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects a union.
///
/// ```compile_fail,E0609
/// use zerocopy::*;
///
/// union Pair {
///     a: [u8; 2],
/// }
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects an enum, even if one of its variants has its name and fields.
///
/// ```compile_fail,E0574
/// use zerocopy::*;
///
/// enum Pair {
///     Pair(u8, u8),
/// }
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
///
/// It rejects an enum variant.
///
/// ```compile_fail,E0573
/// use zerocopy::*;
///
/// enum Enum {
///     Pair(u8, u8),
/// }
/// use Enum::Pair;
/// static_assert_tuple_struct!(Pair(u8, u8));
/// ```
#[cfg(feature = "simd")]
enum StaticAssertTupleStruct {}
