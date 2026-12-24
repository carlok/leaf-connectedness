fn main() {
    println!("cargo:rerun-if-env-changed=CADICAL_LIB");
    if std::env::var("CARGO_FEATURE_SAT").is_ok() {
        let dir = std::env::var("CADICAL_LIB").unwrap_or("/opt/homebrew/opt/cadical/lib".into());
        println!("cargo:rustc-link-search=native={dir}");
        println!("cargo:rustc-link-lib=static=cadical");
        let cxx = if cfg!(target_os = "macos") { "c++" } else { "stdc++" };
        println!("cargo:rustc-link-lib={cxx}");
    }
}
